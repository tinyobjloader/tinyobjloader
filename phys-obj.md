# Rigid-body physics in OBJ and .phys

A physics document starts with `phys_version 1`. Put the document directly in
an OBJ, or add one `physlib relative/file.phys` line in the OBJ. An OBJ can
use either form. Standalone physics files use the same version and records.
Physics records are file-global. Readers can ignore physics when loading OBJ
geometry. Call the opt-in API in `tobj_phys.h` to read it.

```text
phys_version 1
phys_gravity 0 0 -9.81
phys_body ball dynamic 0 0 1 1 0 0 0
phys_mass ball 1 0 0 0 0.1 0.1 0.1 0 0 0
phys_collider ball_shape ball - sphere 0 0 0 1 0 0 0 0.5
phys_collider ground - - plane 0 0 0 1 0 0 0
```

## Records

Separate tokens with spaces or tabs. Use LF or CRLF and start comments with
`#`. IDs are case-sensitive and match `[A-Za-z_][A-Za-z0-9_.-]*`. Records
can use forward references. One record per kind and ID is allowed, except
pairs are keyed by both collider IDs. Gravity and filter records are singletons.
Numbers use the decimal grammar in [subd-obj.md](subd-obj.md) and must convert
to finite binary64. Use `-` only in the positions defined below.

| Record | Arguments |
| --- | --- |
| `phys_gravity` | `gx gy gz` in world space. Default is `0 0 -9.81`. |
| `phys_body` | `id static\|kinematic\|dynamic pose`. Pose is local to world at the reference configuration. |
| `phys_mass` | `body mass cx cy cz Ixx Iyy Izz Ixy Ixz Iyz`. Inertia is about the center of mass in body axes. Dynamic bodies require this record. |
| `phys_material` | `id static_friction dynamic_friction restitution`. |
| `phys_collider` | `id owner material shape pose dimensions...`. Owner `-` means world. Material `-` uses consumer defaults. Primitive pose is local to owner. Box dimensions are full extents. Sphere takes radius. Capsule and cylinder take radius and axial length (capsule length excludes the caps). Plane takes no dimensions. |
| `phys_collider` | `id owner material triangle\|hull asset object` for a mesh. The asset is an OBJ path or `-` for the hosting OBJ. |
| `phys_joint` | `id body0 body1 fixed\|revolute\|prismatic\|spherical\|free\|distance pose0 pose1`. Frames are local to their endpoints. An endpoint can be `-` for world. |
| `phys_limit` | `joint lower upper effort velocity`. Each `-` means unbounded. Distance takes only positional bounds, with `- -` in the last two positions. |
| `phys_joint_dynamics` | `joint damping friction stiffness spring_reference` for a scalar joint. Friction is the magnitude of the resisting effort. |
| `phys_drive` | `id joint gain bias stiffness damping command_low command_high effort_low effort_high`. Clamp command to its supplied bounds, evaluate `gain * command + bias - stiffness * q - damping * qdot`, then clamp effort. Bounds are independently optional. |
| `phys_mimic` | `joint source multiplier offset`. The target coordinate equals source times multiplier plus offset. Joint types must match and mimic relationships must be acyclic. |
| `phys_filter` | `all\|listed`. Default `all` considers distinct owners with at least one non-static endpoint. `listed` admits only explicitly allowed eligible pairs. |
| `phys_pair` | `collider0 collider1 allow\|exclude`. The pair is unordered. |

Coordinates are right-handed, Z-up, in metres, kilograms, seconds and radians.
A pose is `tx ty tz qw qx qy qz`, with a unit quaternion. Joint scalar motion
uses +X. Cylinder and capsule axes and the plane normal use +Z. The C reader
checks unit quaternions, valid mass tensors, bounds, references and record
uniqueness. Equal bounds are represented as an ordinary range.

Mesh paths resolve relative to the physics document and `physlib` relative
to its declaring OBJ. Paths are single relative tokens with forward slashes,
without parent traversal. A named object is one unique `o` block with polygon
faces. Groups inside it do not affect selection. OBJ mesh vertices are in
reference world coordinates. Apply the inverse reference owner pose before
attaching them to the body. An OBJ without physics can still supply a mesh.

The C API parses bytes and reports errors independently of geometry. Supply
a resolver for referenced assets and call `tobj_phys_validate_meshes` for
mesh binding checks. `tobj_phys_free` releases the result. The writer accepts
a parsed scene, emits canonical records, and supports a length query with a
null output buffer. In CMake, link against `tinyobjloader_phys`.

## Offline conversion

Run `tools/physics/tobj-phys import --from usd|urdf|mjcf INPUT --out NEW_DIR`.
Use `--inline` for a single OBJ. By default, a mesh bundle has `scene.phys`
and `collision.obj`, and a primitive-only scene has just `scene.phys`.
Use `--package-dir NAME=PATH` to resolve URDF package mesh references.

The tools use NumPy, the OpenUSD Python bindings for USD, and MuJoCo's Python
bindings and model compiler for MJCF. Invoke them on trusted source documents
and dependencies. USD uses the composed default-time stage and follows the
26.11 reference mass API for analytic colliders, including disabled-body
ownership. Authored complete mass properties can be used with collision
meshes. URDF supports expanded robot descriptions and OBJ/STL collision meshes
with a fixed root. MJCF uses the compiled reference pose and supports direct
affine joint actuators and contact eligibility from compiled masks and excludes.
Engine-specific solver behavior, source plugins, and conversion back to the
source formats are outside the format contract.

Run the C checks with `make -C tests check_phys`, the Lean structural
differential with `make -C tests check_phys_lean`, and the importer fixtures
with `make -C tests check_phys_import`. Set `PHYS_IMPORT_MODES` to select a
subset of installed importers. The differential tests record arity, reference
existence, duplicate detection, and ordering on shared integer fixtures.
