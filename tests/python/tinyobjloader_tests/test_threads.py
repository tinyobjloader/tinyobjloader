"""Concurrent loading (also exercises the GIL-released parse path)."""

import threading

import tinyobjloader as tobj

from ._util import MODELS

THREADS = 8
ITERATIONS = 10


def test_concurrent_loads():
    results = []
    errors = []

    def work():
        try:
            for _ in range(ITERATIONS):
                scene = tobj.load_obj(str(MODELS / "cube.obj"), precision=64)
                results.append(
                    (len(scene.attrib.vertices), len(scene.shapes[0].mesh.indices))
                )
        except BaseException as exc:  # noqa: BLE001 - report from the worker
            errors.append(repr(exc))

    threads = [threading.Thread(target=work) for _ in range(THREADS)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()

    assert errors == []
    assert len(results) == THREADS * ITERATIONS
    assert len(set(results)) == 1
