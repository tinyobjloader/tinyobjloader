# tinyobjloader Python tests

This folder hosts the test project for the Python binding. The binding lives in
`python/`; the wheel is built from the repository root.

## Running

```bash
# from the repository root
python -m build --wheel
python -m pip install dist/*.whl

cd tests/python
uv sync --project .            # pytest only
uv pip install numpy           # optional: exercise the numpy path
uv run --project . pytest -q
```

The tests locate fixtures in `../../models/`, relative to this directory.

## NumPy-optional contract

The extension returns read-only `memoryview` objects; the Python layer wraps
them in `numpy.ndarray` when numpy is importable and otherwise leaves the
memoryviews alone. `test_no_numpy.py` is skipped when numpy is installed and is
run in a dedicated numpy-free environment in CI, so the zero-dependency path is
covered.
