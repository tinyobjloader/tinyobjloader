# Continuous integration

All workflows live in `.github/workflows/`. Pull requests target `release`.

| Workflow | Triggers | What it does |
| --- | --- | --- |
| `unit.yml` | every push and pull request, `v*` tags | `cd tests && make check`: C++ loader, C11 loader, tessellation |
| `tess.yml` | changes under `lib/tess/`, `formal/`, `tiny_obj_c*`, `tobj_*`, `CMakeLists.txt` | `lib/tess` C11 build with gcc and clang, ASan/UBSan build, tessellation proof and OBJ certificate checks (`formal/tools/check_tess_proofs.py`) |
| `physics.yml` | changes to `tobj_phys.*`, `tools/physics/`, `tests/phys*`, `formal/Phys/` | importer fixtures (`make -C tests check_phys_import`, USD/URDF/MJCF) and the Lean model proofs plus C/Lean differential (`make -C tests check_phys_lean`); the C reader itself runs in `unit.yml` via `make check` |
| `python.yml` | changes to the Python binding or the C sources it compiles; `v*` tags; manual | wheels, sdist, PyPI upload (see below) |
| `wasm-package.yml` | changes under `web/`, `tiny_obj_c*`, `tobj_tess*`, `CMakeLists.txt`; manual | native ABI shim test, Emscripten build, `npm test`, headless browser demo check |
| `npm-publish.yml` | `npm-v*` tags only | stages the npm package for 2FA approval (see [releasing.md](releasing.md)) |
| `static.yml` | pushes to `release`; manual | builds the web demo and deploys it to GitHub Pages |
| `cron.yml` | daily | closes stale issues |

Path filters mean a pull request only runs the workflows its files affect.
Path filters are never applied to tag pushes, so release tags always run.

## `python.yml`

| Job | Runs on | Purpose |
| --- | --- | --- |
| `build_wheels` | `ubuntu-latest` (x86_64 manylinux + musllinux), `ubuntu-24.04-arm` (aarch64), `windows-latest` (AMD64), `windows-11-arm` (ARM64), `macos-latest` (arm64, x86_64 cross-built) | cibuildwheel builds `cp311-abi3` and `cp314t` (free-threaded) wheels and runs `pytest tests/python` against each one natively; abi3 wheels are checked with `abi3audit` |
| `test_wheels` | `ubuntu-latest` | installs the abi3 manylinux wheel on Python 3.11, 3.12, 3.13 (with numpy) and 3.14 (without numpy) |
| `sdist` | `ubuntu-latest` | builds the sdist, `twine check --strict`, installs it (compiling from the sdist) and runs the tests |
| `upload_all` | `ubuntu-latest` | `v*` tag pushes only: checks the tag against `pyproject.toml` and publishes to PyPI |

The wheel matrix and test command are configured in `[tool.cibuildwheel]` in
`pyproject.toml`, not in the workflow. cibuildwheel 4.x no longer builds
`cp313t`, so free-threaded wheels are `cp314t` only.

Things the CI does not cover:

* macOS x86_64 wheels are cross-built on arm64 and not executed.
* The free-threaded wheels are tested with numpy installed only.
* Loading files larger than 2 GB is not exercised on any platform.

## Reproducing CI locally

```bash
cd tests && make check                          # unit.yml
cd tests && make check_mtlx check_subd check_skel

uv venv /tmp/tobj-venv && . /tmp/tobj-venv/bin/activate
uv pip install numpy pytest setuptools
uv pip install --no-build-isolation -e .        # builds python/src + the C core
cd tests/python && pytest -q                    # also run once without numpy

python -m build --sdist && twine check --strict dist/*
cibuildwheel --only cp311-manylinux_x86_64 .    # one real wheel, needs docker

cd web && npm run test:native && ./build.sh && npm test   # wasm-package.yml
```

Before pushing, run `bash scripts/prepush-audit.sh` (see `AGENTS.md`).
