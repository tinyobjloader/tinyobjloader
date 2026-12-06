import argparse
import math
from pathlib import Path
import subprocess
import sys
import tempfile


def test(mode, checker, temp):
    root = Path(__file__).resolve().parents[2]
    cli = root / "tools/physics/tobj-phys"
    name = {"urdf":"robot.urdf", "usd":"robot.usda", "mjcf":"robot.xml"}[mode]
    fixture = root / "tests/phys" / name
    out = temp / mode
    again = temp / (mode+"-repeat")
    inline = temp / (mode+"-inline")
    for destination, flags in ((out,[]),(again,[]),(inline,["--inline"])):
        subprocess.run([sys.executable,"-B",cli,"import","--from",mode,fixture,
                        "--out",destination,*flags],check=True)
    doc = out/"scene.phys"
    assert doc.read_bytes()==(again/doc.name).read_bytes()
    for check in (doc,inline/"collision.obj"):
        subprocess.run([checker,check],check=True)
    canonical = subprocess.run([checker,"--dump",doc],check=True,capture_output=True)
    assert canonical.stdout==doc.read_bytes(), "importer output is not canonical"
    records = [row.split() for row in doc.read_text().splitlines()]
    mass, = (row for row in records if row[0]=="phys_mass")
    assert list(map(float,mass[2:]))==[2,0,0,0,1,1,1,0,0,0]
    sphere, = (row for row in records if row[0]=="phys_collider" and row[4]=="sphere")
    assert sphere[4]=="sphere" and float(sphere[-1])==0.5
    limit, = (row for row in records if row[0]=="phys_limit")
    assert math.isclose(float(limit[2]),-1,abs_tol=1e-6)
    assert math.isclose(float(limit[3]),1,abs_tol=1e-6)
    if mode=="mjcf":
        drive, = (row for row in records if row[0]=="phys_drive")
        assert list(map(float,drive[3:9]))==[2,0,0,0,-1,1]
        pair, = (row for row in records if row[0]=="phys_pair")
        assert pair[-1]=="allow"


def urdf_escape(temp):
    cli = Path(__file__).resolve().parents[2] / "tools/physics/tobj-phys"
    (temp/"outside.obj").write_text("v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")
    inner = temp/"inner"
    inner.mkdir()
    for filename in ("../outside.obj", str(temp/"outside.obj"), "file:///etc/hosts",
                     "package://missing/x.obj"):
        source = inner/"escape.urdf"
        source.write_text(f"""<robot name="e"><link name="base"><collision>
          <geometry><mesh filename="{filename}"/></geometry></collision></link></robot>""")
        result = subprocess.run([sys.executable,"-B",cli,"import","--from","urdf",source,
                                 "--out",temp/"escape-out"],capture_output=True,text=True)
        assert result.returncode==1 and "Traceback" not in result.stderr, (filename, result)


def urdf_mesh(checker, temp):
    root = Path(__file__).resolve().parents[2]
    mesh = temp / "tri.obj"
    mesh.write_text("v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n")
    source = temp / "mesh.urdf"
    source.write_text("""<robot name="mesh">
      <link name="base"><collision><origin xyz="1 2 3"/>
        <geometry><mesh filename="package://fixture/tri.obj" scale="-2 3 1"/></geometry>
      </collision></link>
    </robot>""")
    cli = root / "tools/physics/tobj-phys"
    for name, flags in (("mesh_inline",["--inline"]),("mesh_link",[])):
        out = temp / name
        subprocess.run([sys.executable,"-B",cli,"import","--from","urdf",source,
                        "--package-dir",f"fixture={temp}","--out",out,*flags],check=True)
        obj = out / "collision.obj"
        subprocess.run([checker,obj],check=True)
        text = obj.read_text()
        assert "v 1 2 3\nv -1 2 3\nv 1 5 3\nf 3 2 1\n" in text
        if not flags:
            subprocess.run([checker,out/"scene.phys"],check=True)


def usd_conformance(checker, temp):
    from pxr import Gf, Sdf, Usd, UsdGeom, UsdPhysics
    root = Path(__file__).resolve().parents[2]
    cli = root / "tools/physics/tobj-phys"

    def run(name, modify, diagnostic=None):
        src = temp / (name+".usda")
        out = temp / name
        stage = Usd.Stage.CreateNew(str(src))
        UsdGeom.SetStageMetersPerUnit(stage,1)
        UsdGeom.SetStageUpAxis(stage,"Z")
        gravity = UsdPhysics.Scene.Define(stage,"/Scene")
        cube = UsdGeom.Cube.Define(stage,"/Body")
        UsdPhysics.RigidBodyAPI.Apply(cube.GetPrim())
        UsdPhysics.CollisionAPI.Apply(cube.GetPrim())
        mass = UsdPhysics.MassAPI.Apply(cube.GetPrim())
        joint = UsdPhysics.RevoluteJoint.Define(stage,"/Joint")
        joint.CreateBody1Rel().SetTargets([Sdf.Path("/Body")])
        modify(stage,gravity,mass,joint)
        stage.GetRootLayer().Save()
        result = subprocess.run([sys.executable,"-B",cli,"import","--from","usd",src,
                                 "--out",out],capture_output=True,text=True)
        if diagnostic:
            assert result.returncode and diagnostic in result.stderr, result
            assert not out.exists()
        else:
            assert result.returncode == 0, result.stderr
            subprocess.run([checker,out/"scene.phys"],check=True)
            return (out/"scene.phys").read_text()

    run("axes", lambda s,g,m,j:m.CreatePrincipalAxesAttr(Gf.Quatf(1)),
        "principal axes require inertia")
    run("partial_com", lambda s,g,m,j:m.CreateCenterOfMassAttr(Gf.Vec3f(0,-math.inf,0)),
        "invalid center of mass")
    run("negative_mass", lambda s,g,m,j:m.CreateMassAttr(-1), "invalid USD mass")
    run("dangling", lambda s,g,m,j:j.CreateBody0Rel().SetTargets([Sdf.Path("/Missing")]),
        "dangling target")

    def limits(joint, low, high):
        joint.CreateLowerLimitAttr(low)
        joint.CreateUpperLimitAttr(high)

    run("inverted",lambda s,g,m,j:limits(j,10,5),"inverted limits")
    equal=run("equal",lambda s,g,m,j:limits(j,5,5))
    limit, = (line.split() for line in equal.splitlines() if line.startswith("phys_limit "))
    assert limit[2]==limit[3]

    def sdf(stage, *_):
        mesh=UsdGeom.Mesh.Define(stage,"/Mesh")
        UsdPhysics.CollisionAPI.Apply(mesh.GetPrim())
        UsdPhysics.MeshCollisionAPI.Apply(mesh.GetPrim()).CreateApproximationAttr("sdf")

    run("sdf",sdf,"mesh approximation sdf")
    negative=run("gravity",lambda s,g,m,j:g.CreateGravityMagnitudeAttr(-2))
    assert next(line for line in negative.splitlines() if line.startswith("phys_gravity ")).split()[3].startswith("-9.81")

    def plane(stage, *_):
        prim=stage.DefinePrim("/Body/Plane","Plane")
        UsdPhysics.CollisionAPI.Apply(prim)

    run("plane",plane,"plane on dynamic body")

    def disabled(stage, *_):
        child=UsdGeom.Cube.Define(stage,"/Body/Child")
        UsdPhysics.RigidBodyAPI.Apply(child.GetPrim()).CreateRigidBodyEnabledAttr(False)
        UsdPhysics.CollisionAPI.Apply(child.GetPrim())
        UsdPhysics.MassAPI.Apply(child.GetPrim()).CreateMassAttr(500)

    converted=run("disabled",disabled)
    mass, = (line.split() for line in converted.splitlines() if line.startswith("phys_mass "))
    assert math.isclose(float(mass[2]),8500,abs_tol=0.02)

    def analytic_size(stage, *_):
        UsdGeom.Cube.Get(stage,"/Body").CreateSizeAttr(2)

    converted=run("analytic_size",analytic_size)
    mass, = (line.split() for line in converted.splitlines() if line.startswith("phys_mass "))
    assert math.isclose(float(mass[2]),8000,abs_tol=0.02)
    assert math.isclose(float(mass[6]),8000*2/3,abs_tol=0.02)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("checker",type=Path)
    parser.add_argument("modes",nargs="+",choices=("usd","urdf","mjcf"))
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        for mode in args.modes:
            test(mode,args.checker.resolve(),Path(directory))
        if "urdf" in args.modes:
            urdf_mesh(args.checker.resolve(),Path(directory))
            urdf_escape(Path(directory))
        if "usd" in args.modes:
            usd_conformance(args.checker.resolve(),Path(directory))
