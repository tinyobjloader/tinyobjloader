import math

import numpy as np
from xml.etree import ElementTree

from common import IDENTITY, WORLD, Scene, Unsupported, axis_frame, frame, ident, mesh_file, pose, vector


def origin(element):
    if element is None:
        return IDENTITY
    x, y, z = vector(element.get("rpy"), (0,0,0))
    a, b, c = math.cos(x), math.cos(y), math.cos(z)
    d, e, f = math.sin(x), math.sin(y), math.sin(z)
    r = [[c*b,c*e*d-f*a,c*e*a+f*d],
         [f*b,f*e*d+c*a,f*e*a-c*d],[-e,b*d,b*a]]
    return pose(vector(element.get("xyz"), (0,0,0)), r)


class UrdfTreeBuilder(ElementTree.TreeBuilder):
    def doctype(self, name, public_id, system_id):
        raise ValueError("URDF document types are unsupported")


def import_scene(path, packages):
    parser = ElementTree.XMLParser(target=UrdfTreeBuilder())
    root = ElementTree.parse(path, parser=parser).getroot()
    if root.tag != "robot":
        raise ValueError("expected robot root")
    for child in root:
        if child.tag not in ("link","joint","material"):
            raise Unsupported(f"URDF element {child.tag}")
    links = {}
    for link in root.findall("link"):
        name = link.attrib["name"]
        if name in links:
            raise ValueError(f"duplicate link {name}")
        links[name] = link
    edges = {name: [] for name in links}
    parents = set()
    joints = {}
    for joint in root.findall("joint"):
        name = joint.attrib["name"]
        parent = joint.find("parent").attrib["link"]
        child = joint.find("child").attrib["link"]
        if name in joints or child in parents or child not in links:
            raise ValueError(f"{name}: invalid or duplicate joint")
        joints[name] = joint
        parents.add(child)
        edges[parent].append((child,joint))
    roots = sorted(links.keys()-parents)
    if len(roots)!=1:
        raise ValueError("URDF requires one root link")
    scene = Scene()
    scene.add("gravity",0,0,-9.81)
    pending = [(roots[0],WORLD,IDENTITY,True,None)]
    visited = set()
    while pending:
        name,parent,world,static,joint = pending.pop()
        if name in visited:
            raise ValueError(f"{name}: cyclic link tree")
        visited.add(name)
        link = links[name]
        inertial = link.find("inertial")
        kind = joint.get("type") if joint is not None else "fixed"
        if kind not in ("fixed","floating","revolute","continuous","prismatic"):
            raise Unsupported(f"{joint.get('name')}: {kind} joint")
        static = static and kind=="fixed"
        if inertial is None and kind=="fixed" and not static:
            owner = parent
        else:
            owner = scene.body(name,"static" if static else "dynamic",world)
        if inertial is not None:
            local = origin(inertial.find("origin"))
            tensor = inertial.find("inertia").attrib
            xx, yy, zz, xy, xz, yz = (float(tensor["i"+x]) for x in ("xx","yy","zz","xy","xz","yz"))
            rotation = local[:3,:3]
            scene.mass(owner,float(inertial.find("mass").attrib["value"]),
                       local[:3,3],rotation@np.array([[xx,xy,xz],[xy,yy,yz],[xz,yz,zz]])@rotation.T)
        elif kind!="fixed":
            raise ValueError(f"{name}: moving link requires inertial properties")
        relative = np.linalg.inv(scene.poses[owner])@world
        for i,coll in enumerate(link.findall("collision")):
            local = relative@origin(coll.find("origin"))
            geo, = coll.find("geometry")
            label = f"{name}/collision/{i}"
            if geo.tag == "mesh":
                filename = geo.attrib["filename"]
                if filename.startswith("package://"):
                    pkg, _, tail = filename[10:].partition("/")
                    if pkg not in packages:
                        raise ValueError(f"{label}: unknown package {pkg!r}; pass --package-dir")
                    root_dir = packages[pkg].resolve()
                    asset = (root_dir/tail).resolve()
                    if not asset.is_relative_to(root_dir):
                        raise ValueError(f"{label}: mesh escapes its package")
                else:
                    base = path.parent.resolve()
                    asset = (base/filename).resolve()
                    if "://" in filename or not asset.is_relative_to(base):
                        raise ValueError(f"{label}: mesh must be a package:// URI or inside the URDF directory")
                scale = vector(geo.get("scale"),(1,1,1))
                if np.any(scale==0):
                    raise ValueError(f"{label}: zero mesh scale")
                vertices, faces = mesh_file(asset)
                scene.mesh(label,owner,WORLD,"triangle",
                           scene.poses[owner]@local@np.diag([*scale,1]),vertices,faces)
            else:
                if geo.tag=="box":
                    size = vector(geo.get("size"),())
                elif geo.tag=="sphere":
                    size = [float(geo.attrib["radius"])]
                elif geo.tag in ("cylinder","capsule"):
                    size = [float(geo.attrib[k]) for k in ("radius","length")]
                else:
                    raise Unsupported(f"{label}: {geo.tag}")
                if any(x<=0 for x in size):
                    raise ValueError(f"{label}: invalid dimensions")
                scene.add("collider",ident(label),owner,WORLD,geo.tag,*frame(local),*size)
        if joint is not None and owner!=parent:
            name_joint = joint.attrib["name"]
            for child in joint:
                if child.tag not in ("parent","child","origin","axis","limit","dynamics","mimic"):
                    raise Unsupported(f"{name_joint}: {child.tag}")
            axis = joint.find("axis")
            local = axis_frame(vector(axis.get("xyz") if axis is not None else None,(1,0,0)))
            j = scene.joint(name_joint,parent,owner,
                            {"continuous":"revolute","floating":"free"}.get(kind,kind),
                            np.linalg.inv(scene.poses[parent])@world@local,local)
            limit = joint.find("limit")
            if limit is not None and kind in ("revolute","continuous","prismatic"):
                lo, hi, effort, velocity = [limit.get(key,"-") for key in
                                            ("lower","upper","effort","velocity")]
                if kind == "continuous":
                    lo = hi = "-"
                if lo!="-" and hi!="-" and float(lo)>float(hi):
                    raise ValueError(f"{name_joint}: inverted limits")
                scene.add("limit",j,*("-" if v=="-" else float(v)
                                      for v in (lo,hi,effort,velocity)))
                if any(key not in ("lower","upper","effort","velocity") for key in limit.attrib):
                    raise Unsupported(f"{name_joint}: extended joint limits")
            dynamics = joint.find("dynamics")
            if dynamics is not None:
                scene.add("joint_dynamics",j,float(dynamics.get("damping",0)),
                          float(dynamics.get("friction",0)),0,0)
            mimic = joint.find("mimic")
            if mimic is not None:
                if mimic.attrib["joint"] not in joints:
                    raise ValueError(f"{name_joint}: unresolved mimic")
                scene.add("mimic",j,ident(mimic.attrib["joint"]),
                          float(mimic.get("multiplier",1)),float(mimic.get("offset",0)))
        for child,edge in reversed(edges[name]):
            pending.append((child,owner,world@origin(edge.find("origin")),static,edge))
    if len(visited)!=len(links):
        raise ValueError("URDF has disconnected links")
    return scene
