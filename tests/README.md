# Build & Test

## Use makefile

    $ make check

`make check` builds and runs the C11 test suites:

* `check_c` — the C11 loader and tessellator: default, windowed-resume,
  SIMD + multithreading, correctly-rounded float parsing, freestanding
  (no libc), and the tessellation fixtures.
* `check_phys` — the physics sidecar (`tobj_phys`).
* `check_refine` — the face refinement sidecar (`tobj_refine`).

Run a single configuration with `make check_c`, `make check_mtlx`,
`make check_subd`, `make check_skel`, `make check_refine` or
`make check_phys`.

C tests must be run from this directory: fixtures are loaded via
`../models/...`.
