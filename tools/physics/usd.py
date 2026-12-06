import math

import numpy as np
from pxr import Gf, Sdf, Usd, UsdGeom, UsdPhysics, UsdShade

from common import IDENTITY, WORLD, Scene, Unsupported, axis_frame, frame, ident, pose, quat_matrix


def qmatrix(q):
    return quat_matrix([q.GetReal(), *q.GetImaginary()])


def import_scene(path, packages):
    stage = Usd.Stage.Open(str(path))
    if not stage:
        raise ValueError("cannot open USD stage")
    scene = Scene()
    time = Usd.TimeCode.Default()
    cache = UsdGeom.XformCache(time)
    metres = UsdGeom.GetStageMetersPerUnit(stage)
    kilograms = UsdPhysics.GetStageKilogramsPerUnit(stage)
    if not all(math.isfinite(x) and x>0 for x in (metres,kilograms)):
        raise ValueError("invalid stage units")
    basis = pose(rotation=[[1,0,0],[0,0,-1],[0,1,0]]) if (
        UsdGeom.GetStageUpAxis(stage)==UsdGeom.Tokens.y) else IDENTITY
    prims = list(Usd.PrimRange.Stage(stage,Usd.TraverseInstanceProxies()))
    scenes = [p for p in prims if p.IsA(UsdPhysics.Scene)]
    if len(scenes)>1:
        raise Unsupported("multiple physics scenes")
    if scenes:
        g=UsdPhysics.Scene(scenes[0])
        direction=np.array(g.GetGravityDirectionAttr().Get(time))
        magnitude=g.GetGravityMagnitudeAttr().Get(time)
        if not np.isfinite(direction).all() or math.isnan(magnitude) or magnitude==math.inf:
            raise ValueError("invalid USD gravity")
        if np.linalg.norm(direction):
            direction=basis[:3,:3]@direction/np.linalg.norm(direction)
        else:
            direction=np.array([0,0,-1])
        scene.add("gravity",*(direction*(9.81 if magnitude<0 else magnitude*metres)))
    else:
        scene.add("gravity",0,0,-9.81)

    def world(prim):
        t=np.asarray(cache.GetLocalToWorldTransform(prim)).T.copy()
        t[:3,3]*=metres
        return basis@t

    def rigid(t, name):
        scale=np.linalg.norm(t[:3,:3],axis=0)
        if np.any(scale<=0):
            raise Unsupported(f"{name}: singular transform")
        r=t[:3,:3]/scale
        if np.linalg.det(r)<0 or not np.allclose(r.T@r,np.eye(3),atol=1e-6):
            raise Unsupported(f"{name}: reflected or sheared rigid frame")
        return pose(t[:3,3],r),scale

    bodies={}
    body_modes={}
    for prim in prims:
        name=str(prim.GetPath())
        schemas=prim.GetAppliedSchemas()
        if any(s.startswith(("Physx","Newton","MjcPhysics")) for s in schemas):
            raise Unsupported(f"{name}: vendor physics schema")
        if prim.HasAPI(UsdPhysics.ArticulationRootAPI):
            raise Unsupported(f"{name}: articulation root")
        for api_type in (UsdPhysics.RigidBodyAPI, UsdPhysics.CollisionAPI):
            if prim.HasAPI(api_type):
                owners=api_type(prim).GetSimulationOwnerRel().GetForwardedTargets()
                if owners and (len(owners)!=1 or not scenes or owners[0]!=scenes[0].GetPath()):
                    raise Unsupported(f"{name}: simulation owner outside the selected scene")
        if prim.HasAPI(UsdPhysics.MassAPI):
            mass=UsdPhysics.MassAPI(prim)
            for value in (mass.GetMassAttr().Get(time),mass.GetDensityAttr().Get(time)):
                if not math.isfinite(value) or value<0:
                    raise ValueError(f"{name}: invalid USD mass or density")
            center=np.array(mass.GetCenterOfMassAttr().Get(time))
            if not np.isfinite(center).all() and not np.isneginf(center).all():
                raise ValueError(f"{name}: invalid center of mass")
            if mass.GetPrincipalAxesAttr().HasAuthoredValueOpinion() and not any(
                    mass.GetDiagonalInertiaAttr().Get(time)):
                raise ValueError(f"{name}: principal axes require inertia")
        if prim.HasAPI(UsdPhysics.RigidBodyAPI):
            body=UsdPhysics.RigidBodyAPI(prim)
            if body.GetRigidBodyEnabledAttr().Get(time):
                mode="kinematic" if body.GetKinematicEnabledAttr().Get(time) else "dynamic"
                if body.GetVelocityAttr().HasAuthoredValueOpinion() or body.GetAngularVelocityAttr().HasAuthoredValueOpinion():
                    if any(body.GetVelocityAttr().Get(time)) or any(body.GetAngularVelocityAttr().Get(time)):
                        raise Unsupported(f"{name}: initial velocity")
                bodies[prim.GetPath()]=scene.body(name,mode,rigid(world(prim),name)[0])
                body_modes[bodies[prim.GetPath()]]=mode

    def owner(prim):
        p=prim.GetPath()
        while p!=Sdf.Path.absoluteRootPath:
            if p in bodies:
                return bodies[p]
            p=p.GetParentPath()
        return WORLD

    materials={}
    shapes={}
    colliders={}
    enabled=[]
    for prim in prims:
        if not prim.HasAPI(UsdPhysics.CollisionAPI) or not UsdPhysics.CollisionAPI(
                prim).GetCollisionEnabledAttr().Get(time):
            continue
        name=str(prim.GetPath())
        body=owner(prim)
        t=world(prim)
        material=WORLD
        bound,_=UsdShade.MaterialBindingAPI(prim).ComputeBoundMaterial("physics")
        if bound and bound.GetPrim().HasAPI(UsdPhysics.MaterialAPI):
            material=ident(bound.GetPath())
            if material not in materials:
                api=UsdPhysics.MaterialAPI(bound.GetPrim())
                scene.add("material",material,api.GetStaticFrictionAttr().Get(time),
                          api.GetDynamicFrictionAttr().Get(time),api.GetRestitutionAttr().Get(time))
                materials[material]=True
        if prim.IsA(UsdGeom.Mesh):
            mesh=UsdGeom.Mesh(prim)
            approximation=UsdPhysics.MeshCollisionAPI(prim).GetApproximationAttr().Get(time) or "none"
            if approximation not in ("none","convexHull"):
                raise Unsupported(f"{name}: mesh approximation {approximation}")
            if mesh.GetHoleIndicesAttr().Get(time):
                raise Unsupported(f"{name}: mesh holes")
            indices=list(mesh.GetFaceVertexIndicesAttr().Get(time))
            faces=[]
            at=0
            for count in mesh.GetFaceVertexCountsAttr().Get(time):
                faces.append(indices[at:at+count])
                at+=count
            if at!=len(indices):
                raise ValueError(f"{name}: inconsistent mesh faces")
            if mesh.GetOrientationAttr().Get(time)=="leftHanded":
                faces=[face[::-1] for face in faces]
            t[:3,:3]*=metres
            scene.mesh(name,body,material,"hull" if approximation=="convexHull" else "triangle",
                       t,mesh.GetPointsAttr().Get(time),faces)
        else:
            local,scale=rigid(np.linalg.inv(scene.poses[body])@t,name)
            scale*=metres
            volume=0
            inertia=None
            if prim.IsA(UsdGeom.Cube):
                kind="box"
                dimensions=UsdGeom.Cube(prim).GetSizeAttr().Get(time)*scale
                x,y,z=dimensions
                volume=x*y*z
                inertia=np.diag([y*y+z*z,x*x+z*z,x*x+y*y])/12
            elif prim.IsA(UsdGeom.Sphere):
                kind="sphere"
                if not np.allclose(scale,scale[0]):
                    raise Unsupported(f"{name}: nonuniform sphere")
                radius=UsdGeom.Sphere(prim).GetRadiusAttr().Get(time)*scale[0]
                dimensions=[radius]
                volume=4*math.pi*radius**3/3
                inertia=np.eye(3)*2*radius**2/5
            elif prim.IsA(UsdGeom.Cylinder) or prim.IsA(UsdGeom.Capsule) or prim.GetTypeName()=="Plane":
                kind=prim.GetTypeName().lower()
                axis="XYZ".index(str(prim.GetAttribute("axis").Get(time) or "Z"))
                rotation=np.roll(np.eye(3),axis-2,axis=0)
                local=local@pose(rotation=rotation)
                if kind=="plane":
                    if body_modes.get(body)=="dynamic":
                        raise ValueError(f"{name}: plane on dynamic body")
                    dimensions=[]
                else:
                    radial=np.delete(scale,axis)
                    if not np.allclose(radial,radial[0]) or (kind=="capsule" and not np.allclose(scale,scale[0])):
                        raise Unsupported(f"{name}: nonuniform radial scale")
                    radius=prim.GetAttribute("radius").Get(time)*radial[0]
                    height=prim.GetAttribute("height").Get(time)*scale[axis]
                    dimensions=[radius,height]
                    tube=math.pi*radius**2*height
                    if kind=="cylinder":
                        volume=tube
                        transverse=(3*radius**2+height**2)/12
                        axial=radius**2/2
                    else:
                        caps=4*math.pi*radius**3/3
                        volume=tube+caps
                        transverse=(tube*(3*radius**2+height**2)/12+
                                    caps*(2*radius**2/5+height**2/4+3*height*radius/8))/volume
                        axial=(tube*radius**2/2+caps*2*radius**2/5)/volume
                    inertia=np.diag([transverse,transverse,axial])
            else:
                raise Unsupported(f"{name}: collision geometry {prim.GetTypeName()}")
            if any(d<=0 for d in dimensions):
                raise ValueError(f"{name}: invalid collider dimensions")
            scene.add("collider",ident(name),body,material,kind,*frame(local),*dimensions)
            if inertia is not None:
                shapes[prim.GetPath()]=(volume,inertia,local,body)
        colliders[prim.GetPath()]=(ident(name),body)
        enabled.append(prim.GetPath())

    for path_key, body in bodies.items():
        prim=stage.GetPrimAtPath(path_key)
        api=UsdPhysics.MassAPI(prim)
        attrs=prim.HasAPI(UsdPhysics.MassAPI)
        mass=api.GetMassAttr().Get(time) if attrs else 0
        diagonal=np.array(api.GetDiagonalInertiaAttr().Get(time) if attrs else [0,0,0])
        center=np.array(api.GetCenterOfMassAttr().Get(time) if attrs else [-math.inf]*3)
        if mass>0 and np.all(diagonal>0) and np.isfinite(center).all():
            axes=api.GetPrincipalAxesAttr().Get(time)
            inertia_rotation=qmatrix(axes) if axes.GetLength()>0 else np.eye(3)
            tensor=inertia_rotation@np.diag(diagonal)@inertia_rotation.T
            scene.mass(body,kilograms*mass,metres*center,kilograms*metres**2*tensor)
            continue
        owned=[p for p in enabled if colliders[p][1]==body]
        if not owned or any(p not in shapes for p in owned):
            if UsdPhysics.RigidBodyAPI(prim).GetKinematicEnabledAttr().Get(time) and not owned:
                continue
            raise Unsupported(f"{path_key}: complete mass properties required for mesh or empty body")

        def info(collider):
            volume,inertia,local,_=shapes[collider.GetPath()]
            result=UsdPhysics.RigidBodyAPI.MassInformation()
            result.volume=volume/metres**3
            result.inertia=Gf.Matrix3f(*(inertia*volume/metres**5).ravel().tolist())
            result.localPos=Gf.Vec3f(*(local[:3,3]/metres))
            result.localRot=Gf.Quatf(*frame(local)[3:])
            result.centerOfMass=Gf.Vec3f(0)
            return result

        mass, diagonal, center, axes=UsdPhysics.RigidBodyAPI(prim).ComputeMassProperties(info)
        r=qmatrix(axes)
        scene.mass(body,mass*kilograms,np.asarray(center)*metres,
                   r@np.diag(diagonal)@r.T*kilograms*metres**2)

    excluded=set()
    def exclude(first,second):
        for a in first:
            for b in second:
                if a!=b:
                    excluded.add(tuple(sorted((a,b))))
    def members(path_key):
        if path_key in bodies:
            return [c for c,b in colliders.values() if b==bodies[path_key]]
        return [c for p,(c,_) in colliders.items() if p.HasPrefix(path_key)]
    for prim in prims:
        name=str(prim.GetPath())
        if prim.HasAPI(UsdPhysics.FilteredPairsAPI):
            for target in UsdPhysics.FilteredPairsAPI(prim).GetFilteredPairsRel().GetForwardedTargets():
                if not stage.GetPrimAtPath(target):
                    raise ValueError(f"{name}: dangling filtered pair {target}")
                exclude(members(prim.GetPath()),members(target))
        if prim.IsA(UsdPhysics.CollisionGroup):
            group=UsdPhysics.CollisionGroup(prim)
            if group.GetInvertFilteredGroupsAttr().Get(time) or group.GetMergeGroupNameAttr().Get(time):
                raise Unsupported(f"{name}: inverted or merged collision group")
            query=group.GetCollidersCollectionAPI().ComputeMembershipQuery()
            first=[colliders[p][0] for p in enabled if query.IsPathIncluded(p)]
            for target in group.GetFilteredGroupsRel().GetForwardedTargets():
                other=UsdPhysics.CollisionGroup.Get(stage,target)
                if not other:
                    raise ValueError(f"{name}: dangling collision group {target}")
                query=other.GetCollidersCollectionAPI().ComputeMembershipQuery()
                exclude(first,[colliders[p][0] for p in enabled if query.IsPathIncluded(p)])
        if not prim.IsA(UsdPhysics.Joint):
            continue
        api=UsdPhysics.Joint(prim)
        if not api.GetJointEnabledAttr().Get(time):
            continue
        if api.GetBreakForceAttr().HasAuthoredValueOpinion() or api.GetBreakTorqueAttr().HasAuthoredValueOpinion():
            raise Unsupported(f"{name}: breakable joint")
        kinds={"PhysicsFixedJoint":"fixed","PhysicsRevoluteJoint":"revolute",
               "PhysicsPrismaticJoint":"prismatic","PhysicsSphericalJoint":"spherical",
               "PhysicsDistanceJoint":"distance"}
        kind=kinds.get(str(prim.GetTypeName()))
        if kind is None:
            raise Unsupported(f"{name}: generic joint")
        endpoints=[]
        frames=[]
        target_paths=[]
        for i,rel in enumerate((api.GetBody0Rel(),api.GetBody1Rel())):
            targets=rel.GetForwardedTargets()
            if len(targets)>1:
                raise Unsupported(f"{name}: multiple targets on one endpoint")
            pos=np.array(prim.GetAttribute(f"physics:localPos{i}").Get(time))*metres
            rot=qmatrix(prim.GetAttribute(f"physics:localRot{i}").Get(time))
            if targets:
                target=stage.GetPrimAtPath(targets[0])
                if not target or not UsdGeom.Xformable(target):
                    raise ValueError(f"{name}: dangling target {targets[0]}")
                endpoint=owner(target)
                matrix,scale=rigid(world(target),name)
                local=np.linalg.inv(scene.poses[endpoint])@matrix@pose(pos*scale,rot)
            else:
                endpoint=WORLD
                local=basis@pose(pos,rot)
            if kind in ("revolute","prismatic"):
                axis="XYZ".index(str(prim.GetAttribute("physics:axis").Get(time)))
                local=local@axis_frame(np.eye(3)[axis])
            target_paths.append(targets[0] if targets else None)
            endpoints.append(endpoint)
            frames.append(local)
        if endpoints[0]==endpoints[1]:
            raise ValueError(f"{name}: joint resolves to identical endpoints")
        joint=scene.joint(name,*endpoints,kind,*frames)
        if all(target_paths) and not api.GetCollisionEnabledAttr().Get(time):
            groups = [[c for c,b in colliders.values() if b==endpoint] if endpoint!=WORLD
                      else members(target) for endpoint,target in zip(endpoints,target_paths)]
            exclude(*groups)
        if kind in ("revolute","prismatic","distance"):
            if kind=="distance":
                keys=("minDistance","maxDistance")
                scale=metres
            else:
                keys=("lowerLimit","upperLimit")
                scale=math.pi/180 if kind=="revolute" else metres
            raw=[prim.GetAttribute("physics:"+key).Get(time) for key in keys]
            values=["-" if math.isinf(v) and (v<0 if i==0 else v>0) or
                    (kind=="distance" and v<0) else v*scale for i,v in enumerate(raw)]
            if "-" not in values and values[0]>values[1]:
                raise ValueError(f"{name}: inverted limits")
            scene.add("limit",joint,*values,"-","-")
        if kind=="spherical" and any(prim.GetAttribute("physics:"+key).Get(time)>=0
                                    for key in ("coneAngle0Limit","coneAngle1Limit")):
            raise Unsupported(f"{name}: spherical cone limit")
        for schema in prim.GetAppliedSchemas():
            if schema.startswith("PhysicsLimitAPI"):
                raise Unsupported(f"{name}: multi-axis limits")
            if not schema.startswith("PhysicsDriveAPI:"):
                continue
            axis=schema.split(":",1)[1]
            drive=UsdPhysics.DriveAPI.Get(prim,axis)
            if (kind,axis) not in (("revolute","angular"),("prismatic","linear")) or drive.GetTypeAttr().Get(time)!="force":
                raise Unsupported(f"{name}: unsupported drive")
            effort=kilograms*(metres**2 if kind=="revolute" else metres)
            coord=math.pi/180 if kind=="revolute" else metres
            kp=drive.GetStiffnessAttr().Get(time)*effort/coord
            kd=drive.GetDampingAttr().Get(time)*effort/coord
            bias=coord*(kp*drive.GetTargetPositionAttr().Get(time)+kd*drive.GetTargetVelocityAttr().Get(time))
            cap=drive.GetMaxForceAttr().Get(time)*effort
            scene.add("drive",ident(name+"/"+axis),joint,0,bias,kp,kd,"-","-",
                      "-" if cap==math.inf else -cap,"-" if cap==math.inf else cap)
    for pair in sorted(excluded):
        scene.add("pair",*pair,"exclude")
    return scene
