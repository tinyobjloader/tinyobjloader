"""Shared SI scene and transform utilities for the offline importers."""
import math
import re

import numpy as np

IDENTITY = np.eye(4)
WORLD = "-"


class Unsupported(ValueError):
    pass


def ident(name):
    encoded = str(name).encode()
    return "id_" + "".join(chr(c) if (48<=c<=57 or 65<=c<=90 or 97<=c<=122)
                           else f"_{c:02x}" for c in encoded)


def vector(text, default):
    return np.array(default if text is None else [float(x) for x in text.split()])


def pose(position=(0, 0, 0), rotation=None):
    transform = np.eye(4)
    transform[:3, 3] = position
    if rotation is not None:
        transform[:3, :3] = rotation
    return transform


def quat_matrix(q):
    w, x, y, z = q
    return np.array([
        [1 - 2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w)],
        [2*(x*y+z*w), 1 - 2*(x*x+z*z), 2*(y*z-x*w)],
        [2*(x*z-y*w), 2*(y*z+x*w), 1 - 2*(x*x+y*y)],
    ])


def quaternion(r):
    k = np.array([
        [r[0,0]-r[1,1]-r[2,2], r[1,0]+r[0,1], r[2,0]+r[0,2], r[2,1]-r[1,2]],
        [r[1,0]+r[0,1], r[1,1]-r[0,0]-r[2,2], r[2,1]+r[1,2], r[0,2]-r[2,0]],
        [r[2,0]+r[0,2], r[2,1]+r[1,2], r[2,2]-r[0,0]-r[1,1], r[1,0]-r[0,1]],
        [r[2,1]-r[1,2], r[0,2]-r[2,0], r[1,0]-r[0,1], np.trace(r)],
    ])
    x, y, z, w = np.linalg.eigh(k)[1][:, -1]
    q = np.array([w, x, y, z])
    return -q if next(value for value in q if abs(value)>1e-15) < 0 else q


def axis_frame(axis):
    x = np.array(axis, dtype=float)
    length = np.linalg.norm(x)
    if not length:
        raise ValueError("zero joint axis")
    x /= length
    seed = np.eye(3)[np.argmin(abs(x))]
    z = np.cross(x, seed)
    z /= np.linalg.norm(z)
    return pose(rotation=np.column_stack((x, np.cross(z, x), z)))


def frame(t):
    return (*t[:3, 3], *quaternion(t[:3, :3]))


def token(value):
    if isinstance(value, str):
        return value
    value = float(value)
    if not math.isfinite(value):
        raise ValueError("nonfinite physics value")
    return format(value if value else 0.0, ".17g")


class Scene:
    def __init__(self):
        self.rows = []
        self.meshes = []
        self.poses = {WORLD: IDENTITY}

    def add(self, keyword, *values):
        self.rows.append((keyword, *(token(value) for value in values)))

    def body(self, name, mode, transform):
        body = ident(name)
        self.poses[body] = transform
        self.add("body", body, mode, *frame(transform))
        return body

    def mass(self, body, mass, center, inertia):
        if (not math.isfinite(mass) or mass <= 0 or
                not np.isfinite(inertia).all() or not np.isfinite(center).all()):
            raise ValueError(f"{body}: invalid mass properties")
        eigen = np.linalg.eigvalsh(inertia)
        if eigen[0] <= 0 or eigen[2] > (eigen[0] + eigen[1]) * (1 + 1e-10):
            raise ValueError(f"{body}: invalid inertia tensor")
        self.add("mass", body, mass, *center, *(
            inertia[i,j] for i,j in ((0,0),(1,1),(2,2),(0,1),(0,2),(1,2))))

    def joint(self, name, first, second, kind, frame0, frame1):
        joint = ident(name)
        self.add("joint", joint, first, second, kind, *frame(frame0), *frame(frame1))
        return joint

    def mesh(self, name, owner, material, kind, transform, vertices, faces):
        collider = ident(name)
        points = np.asarray(vertices) @ transform[:3,:3].T + transform[:3,3]
        if not len(points) or not faces or not np.isfinite(points).all():
            raise ValueError(f"{name}: empty or nonfinite mesh")
        if any(len(face) < 3 or any(i < 0 or i >= len(points) for i in face)
               for face in faces):
            raise ValueError(f"{name}: invalid mesh face indices")
        if np.linalg.det(transform[:3,:3]) < 0:
            faces = [face[::-1] for face in faces]
        self.meshes.append((collider, points, faces))
        self.add("collider", collider, owner, material, kind, "collision.obj", collider)

    def text(self, inline=False):
        kinds = ("gravity","body","mass","material","collider","joint",
                 "limit","joint_dynamics","drive","mimic","filter","pair")
        rows = sorted(self.rows, key=lambda row: (kinds.index(row[0]),row[1:]))
        seen = set()
        bodies = {r[1]:r[2] for r in rows if r[0]=="body"}
        masses = {r[1] for r in rows if r[0]=="mass"}
        materials = {r[1] for r in rows if r[0]=="material"}
        colliders = {r[1] for r in rows if r[0]=="collider"}
        joints = {r[1]:r[4] for r in rows if r[0]=="joint"}
        mimic = {r[1]:r[2] for r in rows if r[0]=="mimic"}
        if len(rows)>100000:
            raise ValueError("physics record limit exceeded")
        for row in rows:
            kind = row[0]
            key = row[:3] if kind == "pair" else row[:2]
            if kind in ("filter", "gravity"):
                key = row[:1]
            if key in seen:
                raise ValueError(f"duplicate physics record {key}")
            seen.add(key)
            if kind=="body" and row[2]=="dynamic" and row[1] not in masses:
                raise ValueError(f"{row[1]}: dynamic body requires mass properties")
            if kind=="collider" and (row[2] not in bodies.keys()|{WORLD} or
                                     row[3] not in materials|{WORLD}):
                raise ValueError(f"{row[1]}: missing collider owner or material")
            if kind=="material":
                static_friction,dynamic_friction,restitution = map(float,row[2:5])
                if min(static_friction,dynamic_friction,restitution)<0 or restitution>1:
                    raise ValueError(f"{row[1]}: invalid physical material")
            if kind=="collider" and row[4]=="plane" and bodies.get(row[2])=="dynamic":
                raise ValueError(f"{row[1]}: plane on dynamic body")
            if kind=="joint" and (row[2]==row[3] or
                 any(owner!=WORLD and owner not in bodies for owner in row[2:4])):
                raise ValueError(f"{row[1]}: invalid joint endpoints")
            if kind=="pair" and (row[1]==row[2] or any(x not in colliders for x in row[1:3])):
                raise ValueError(f"{row[1]}: invalid collider pair")
            if kind in ("limit","joint_dynamics","drive","mimic"):
                joint=row[2] if kind=="drive" else row[1]
                allowed=("revolute","prismatic","distance") if kind=="limit" else ("revolute","prismatic")
                if joints.get(joint) not in allowed:
                    raise ValueError(f"{joint}: invalid joint parameter record")
                if kind=="mimic" and joints[joint]!=joints.get(row[2]):
                    raise ValueError(f"{joint}: incompatible mimic source")
                if kind=="joint_dynamics" and min(map(float,row[2:5]))<0:
                    raise ValueError(f"{joint}: invalid passive joint dynamics")
                if kind=="drive":
                    bounds=[None if x=="-" else float(x) for x in row[7:11]]
                    if min(map(float,row[5:7]))<0 or any(
                        a is not None and b is not None and a>b
                        for a,b in zip(bounds[::2],bounds[1::2])
                    ):
                        raise ValueError(f"{joint}: invalid drive gains or bounds")
                if kind=="limit":
                    low,high,effort,velocity=[None if x=="-" else float(x) for x in row[2:6]]
                    if ((low is not None and high is not None and low>high) or
                        any(x is not None and x<0 for x in (effort,velocity)) or
                        (joints[joint]=="distance" and any(x is not None and x<0 for x in (low,high)))):
                        raise ValueError(f"{joint}: invalid limits")
        done = set()
        for start in mimic:
            chain = set()
            joint = start
            while joint in mimic and joint not in done:
                if joint in chain:
                    raise ValueError(f"{start}: cyclic mimic relationship")
                chain.add(joint)
                joint = mimic[joint]
            done.update(chain)
        lines = ["phys_version 1"]
        for row in rows:
            if inline and row[0]=="collider" and row[4] in ("hull","triangle"):
                row=(*row[:5],"-",row[6])
            lines.append("phys_" + " ".join(row))
        if any(len(line)>4096 for line in lines):
            raise ValueError("physics line limit exceeded")
        return "\n".join(lines)+"\n"

    def obj(self):
        output = []
        base = 1
        for name, vertices, faces in sorted(self.meshes, key=lambda item: item[0]):
            output.append(f"o {name}\n")
            output.extend("v " + " ".join(map(token, v)) + "\n" for v in vertices)
            output.extend("f " + " ".join(str(base+i) for i in face) + "\n" for face in faces)
            base += len(vertices)
        return "".join(output)


def mesh_file(path):
    import struct
    if path.suffix.lower() == ".obj":
        vertices, faces = [], []
        for line in path.read_text().splitlines():
            fields = line.split("#",1)[0].split()
            if fields and fields[0] == "v":
                vertices.append([float(x) for x in fields[1:4]])
            elif fields and fields[0] == "f":
                face = [int(x.split("/")[0]) for x in fields[1:]]
                faces.append([i-1 if i>0 else len(vertices)+i if i<0 else -1
                              for i in face])
        return vertices, faces
    if path.suffix.lower() != ".stl":
        raise Unsupported(f"{path}: expected OBJ or STL")
    data = path.read_bytes()
    if len(data)>=84 and len(data)==84+50*struct.unpack_from("<I",data,80)[0]:
        vertices = [struct.unpack_from("<fff",data,offset+12+12*i)
                    for offset in range(84,len(data),50) for i in range(3)]
    else:
        vertices = [tuple(map(float,m.split())) for m in
                    re.findall(r"^\s*vertex\s+([^\r\n]+)",data.decode("ascii"),re.M)]
    if len(vertices)%3:
        raise ValueError(f"{path}: incomplete STL triangle")
    return vertices, [tuple(range(i,i+3)) for i in range(0,len(vertices),3)]
