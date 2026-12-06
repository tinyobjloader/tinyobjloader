"""Compare C and Lean on the shared structural subset and integer scalars."""
from pathlib import Path
import random
import subprocess
import sys
import tempfile

lean, model, checker = sys.argv[1:]
random.seed(91)
with tempfile.TemporaryDirectory() as temp:
    path = Path(temp) / "scene.phys"
    for i in range(15):
        rows = [
            "phys_gravity 0 0 -10",
            "phys_body arm dynamic 0 0 0 1 0 0 0",
            "phys_mass arm 1 0 0 0 1 1 1 0 0 0",
            "phys_joint" +
            " hinge - arm revolute 0 0 0 1 0 0 0 0 0 0 1 0 0 0",
            f"phys_limit hinge - {i} - -",
        ]
        if i % 3 == 1:
            rows.pop(2)
        if i % 3 == 2:
            rows.append(rows[0])
        random.shuffle(rows)
        path.write_text("phys_version 1\n" + "\n".join(rows) + "\n")
        native = subprocess.run([checker, "--dump", path], capture_output=True)
        reference = subprocess.run([lean, "--run", model, path], capture_output=True)
        assert native.returncode == reference.returncode, (native, reference)
        assert native.stdout == reference.stdout, (native, reference)
