"""Error handling: I/O, limits, closed scenes and bad buffers."""

import array

import pytest
import tinyobjloader as tobj
from tinyobjloader import _core

from ._util import MODELS

MINIMAL = b"v 0 0 0\nv 1 0 0\nv 0 1 0\nf 1 2 3\n"


def test_missing_file():
    with pytest.raises(tobj.LoadError):
        tobj.load_obj(str(MODELS / "definitely-not-here.obj"))


def test_max_vertices_limit():
    with pytest.raises(tobj.LoadError, match="limit exceeded"):
        tobj.load_obj_from_memory(MINIMAL, max_vertices=1)


def test_max_input_bytes_limit():
    with pytest.raises(tobj.LoadError, match="limit exceeded"):
        tobj.load_obj_from_memory(MINIMAL, max_input_bytes=4)


def test_file_load_limits():
    for option in ({"max_vertices": 1}, {"max_input_bytes": 4}):
        with pytest.raises(tobj.LoadError, match="limit exceeded"):
            tobj.load_obj(str(MODELS / "cube.obj"), **option)


def test_malformed_input_is_reported():
    with pytest.raises(tobj.LoadError, match="parse error"):
        tobj.load_obj_from_memory(b"vw x y z\n")


def test_load_error_is_an_exception():
    assert issubclass(tobj.LoadError, Exception)


def test_subd_rejects_bad_index_buffer():
    with pytest.raises(ValueError):
        _core.subd_analyze([], array.array("I", [3]), array.array("i", [0, 1]))


