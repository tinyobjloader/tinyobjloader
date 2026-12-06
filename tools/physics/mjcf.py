from itertools import combinations

import mujoco as mj
import numpy as np

from common import IDENTITY, WORLD, Scene, Unsupported, axis_frame, frame, ident, pose, quat_matrix


def import_scene(path, packages):
    m = mj.MjModel.from_xml_path(str(path))
    if any(getattr(m,key,0) for key in ("ntendon","neq","nflex","npair","nplugin")):
        raise Unsupported("tendons, equality, flex, custom contact pairs or plugins")
    scene = Scene()
    scene.add("gravity", *(np.zeros(3) if m.opt.disableflags &
              mj.mjtDisableBit.mjDSBL_GRAVITY else m.opt.gravity))
    data = mj.MjData(m)
    mj.mj_kinematics(m,data)
    owners = [WORLD]
    joints = {}
    for b in range(1,m.nbody):
        world = pose(data.xpos[b],data.xmat[b].reshape(3,3))
        parent = owners[m.body_parentid[b]]
        if m.body_jntnum[b]>1:
            raise Unsupported(f"body {b}: multiple joints")
        if m.body_mocapid[b]>=0:
            mode="kinematic"
        else:
            mode="dynamic" if m.body_weldid[b] else "static"
        if mode=="dynamic" and not m.body_jntnum[b] and m.body_mass[b]<=0:
            owners.append(parent)
            continue
        owner = scene.body(f"body/{b}",mode,world)
        owners.append(owner)
        if m.body_mass[b]>0:
            r=quat_matrix(m.body_iquat[b])
            scene.mass(owner,m.body_mass[b],m.body_ipos[b],r@np.diag(m.body_inertia[b])@r.T)
        if m.body_jntnum[b]:
            j=m.body_jntadr[b]
            kind={mj.mjtJoint.mjJNT_HINGE:"revolute",mj.mjtJoint.mjJNT_SLIDE:"prismatic",
                  mj.mjtJoint.mjJNT_BALL:"spherical",mj.mjtJoint.mjJNT_FREE:"free"}[m.jnt_type[j]]
            local=axis_frame(m.jnt_axis[j]) if kind in ("revolute","prismatic") else IDENTITY.copy()
            local[:3,3]=m.jnt_pos[j]
        else:
            if mode!="dynamic":
                continue
            j=None
            kind="fixed"
            local=IDENTITY
        name=scene.joint(f"joint/{b}",parent,owner, kind,
                         np.linalg.inv(scene.poses[parent])@world@local,local)
        if j is None:
            continue
        if kind not in ("revolute","prismatic"):
            if m.jnt_limited[j]:
                raise Unsupported(f"joint {j}: non-scalar limits")
            continue
        zero=m.qpos0[m.jnt_qposadr[j]]
        joints[j]=(name,zero)
        if m.jnt_limited[j]:
            scene.add("limit",name,*(m.jnt_range[j]-zero),"-","-")
        dof=m.jnt_dofadr[j]
        if m.dof_armature[dof] != 0:
            raise Unsupported(f"joint {j}: armature")
        if m.dof_damping[dof] or m.dof_frictionloss[dof] or m.jnt_stiffness[j]:
            scene.add("joint_dynamics",name,m.dof_damping[dof],m.dof_frictionloss[dof],
                      m.jnt_stiffness[j],m.qpos_spring[m.jnt_qposadr[j]]-zero)
    geoms=[]
    defaults=mj.MjModel.from_xml_string("<mujoco><worldbody><geom size='1'/></worldbody></mujoco>")
    contact_fields=("geom_margin","geom_gap","geom_priority","geom_solmix",
                    "geom_solref","geom_solimp")
    for g in range(m.ngeom):
        if not (m.geom_contype[g] or m.geom_conaffinity[g]):
            continue
        b=m.geom_bodyid[g]
        owner=owners[b]
        world=(
            pose(data.xpos[b],data.xmat[b].reshape(3,3))@pose(m.geom_pos[g],quat_matrix(m.geom_quat[g])))
        name=f"geom/{g}"
        material=ident(name)
        if m.geom_condim[g] not in (1,3):
            raise Unsupported(f"geom {g}: contact dimension {m.geom_condim[g]}")
        for field in contact_fields:
            if not np.allclose(getattr(m,field)[g],getattr(defaults,field)[0]):
                raise Unsupported(f"geom {g}: unsupported contact parameter {field}")
        friction=m.geom_friction[g,0] if m.geom_condim[g]==3 else 0
        scene.add("material",material,friction,friction,0)
        kind=m.geom_type[g]
        size=m.geom_size[g]
        if kind==mj.mjtGeom.mjGEOM_MESH:
            mesh=m.geom_dataid[g]
            vertices=m.mesh_vert[m.mesh_vertadr[mesh]:m.mesh_vertadr[mesh]+m.mesh_vertnum[mesh]]
            faces=m.mesh_face[m.mesh_faceadr[mesh]:m.mesh_faceadr[mesh]+m.mesh_facenum[mesh]]
            scene.mesh(name,owner,material,"hull",world,vertices,faces.tolist())
        else:
            shapes={mj.mjtGeom.mjGEOM_BOX:("box",2*size),
                    mj.mjtGeom.mjGEOM_SPHERE:("sphere",size[:1]),
                    mj.mjtGeom.mjGEOM_CAPSULE:("capsule",[size[0],2*size[1]]),
                    mj.mjtGeom.mjGEOM_CYLINDER:("cylinder",[size[0],2*size[1]]),
                    mj.mjtGeom.mjGEOM_PLANE:("plane",[])}
            if kind not in shapes:
                raise Unsupported(f"geom {g}: unsupported shape {kind}")
            mode,dimensions=shapes[kind]
            scene.add("collider",ident(name),owner,material,mode,
                      *frame(np.linalg.inv(scene.poses[owner])@world),*dimensions)
        geoms.append((g,b,ident(name)))
    scene.add("filter","listed")
    if len(geoms)>1400:
        raise Unsupported("too many colliders for explicit MJCF pair filtering")
    if not m.opt.disableflags & mj.mjtDisableBit.mjDSBL_CONTACT:
        exclusions=set(m.exclude_signature)
        filter_parent=not m.opt.disableflags & mj.mjtDisableBit.mjDSBL_FILTERPARENT
        for (a,b,id0),(c,d,id1) in combinations(geoms,2):
            wb,wd=m.body_weldid[b],m.body_weldid[d]
            if wb==wd or (min(b,d)<<16 | max(b,d)) in exclusions:
                continue
            if filter_parent and wb and wd and (m.body_weldid[m.body_parentid[wb]]==wd or
                                                m.body_weldid[m.body_parentid[wd]]==wb):
                continue
            if (m.geom_contype[a]&m.geom_conaffinity[c] or
                    m.geom_contype[c]&m.geom_conaffinity[a]):
                scene.add("pair",*sorted((id0,id1)),"allow")
    if np.any(getattr(m,"jnt_actfrclimited",False)):
        raise Unsupported("aggregate joint actuator force limits")
    for i in range(m.nu):
        j=m.actuator_trnid[i,0]
        if (m.actuator_trntype[i]!=mj.mjtTrn.mjTRN_JOINT or j not in joints or
                m.actuator_dyntype[i]!=mj.mjtDyn.mjDYN_NONE or
                m.actuator_gaintype[i]!=mj.mjtGain.mjGAIN_FIXED or
                m.actuator_biastype[i] not in (mj.mjtBias.mjBIAS_NONE,mj.mjtBias.mjBIAS_AFFINE)):
            raise Unsupported(f"actuator {i}: unsupported transmission or law")
        joint,zero=joints[j]
        gear=m.actuator_gear[i,0]
        bias, slope, damping = (m.actuator_biasprm[i,:3] if
            m.actuator_biastype[i]==mj.mjtBias.mjBIAS_AFFINE else np.zeros(3))
        if slope>0 or damping>0:
            raise Unsupported(f"actuator {i}: positive feedback")
        control=m.actuator_ctrlrange[i] if m.actuator_ctrllimited[i] else ["-","-"]
        force=sorted(gear*m.actuator_forcerange[i]) if m.actuator_forcelimited[i] else ["-","-"]
        scene.add("drive",ident(f"actuator/{i}"),joint, gear*m.actuator_gainprm[i,0],
                  gear*(bias+slope*gear*zero),-slope*gear**2,-damping*gear**2,*control,*force)
    return scene
