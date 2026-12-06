"""Compare the C reader with the Lean model on generated documents.

Every document uses integer-valued numbers that satisfy the C reader's numeric
rules, so the two must agree on acceptance and on canonical output. Mutations
target the structural rules the model specifies.
"""
from pathlib import Path
import random
import subprocess
import sys

POSE = "0 0 0 1 0 0 0"
BASE = [
    "phys_gravity 0 0 -10",
    "phys_filter listed",
    "phys_material rubber 1 1 0",
    "phys_body base static " + POSE,
    "phys_body arm dynamic " + POSE,
    "phys_body tip kinematic " + POSE,
    "phys_mass arm 2 0 0 0 1 1 1 0 0 0",
    "phys_collider c_box arm rubber box " + POSE + " 1 2 3",
    "phys_collider c_ball tip - sphere " + POSE + " 1",
    "phys_collider c_cap tip - capsule " + POSE + " 1 2",
    "phys_collider c_floor - - plane " + POSE,
    "phys_collider c_mesh base - triangle meshes/floor.obj floor",
    "phys_joint hinge base arm revolute " + POSE + " " + POSE,
    "phys_joint slide arm tip revolute " + POSE + " " + POSE,
    "phys_joint rope - tip distance " + POSE + " " + POSE,
    "phys_joint ball tip - spherical " + POSE + " " + POSE,
    "phys_limit hinge -1 1 5 -",
    "phys_limit rope 0 3 - -",
    "phys_joint_dynamics hinge 1 0 0 0",
    "phys_drive motor hinge 1 0 10 1 -1 1 - -",
    "phys_mimic slide hinge -1 0",
    "phys_pair c_box c_ball allow",
    "phys_pair c_floor c_cap exclude",
]


def mutations(rows, rng):
    i = rng.randrange(len(rows))
    words = rows[i].split()
    choice = rng.randrange(12)
    if choice == 0:
        del rows[i]
    elif choice == 1:
        rows.append(rows[i])
    elif choice == 2 and words[0] == "phys_pair":
        words[1], words[2] = words[2], words[1]
    elif choice == 3 and len(words) > 2:
        words[2] = rng.choice(["wobbly", "ghost", "-", "9bad", "a/b"])
    elif choice == 4 and len(words) > 1:
        words[1] = rng.choice(["ghost", "-", "x.y-z", "c_ball", "hinge"])
    elif choice == 5:
        rows.append("phys_mimic hinge slide 1 0")
    elif choice == 6 and words[0] == "phys_joint":
        words[4] = rng.choice(["fixed", "prismatic", "free", "distance", "hover"])
    elif choice == 7:
        words.insert(rng.randrange(1, len(words) + 1), "-")
    elif choice == 8 and len(words) > 2:
        del words[-1]
    elif choice == 9:
        rows.insert(rng.randrange(len(rows) + 1), rng.choice(
            ["phys_unknown 1", "phys_version 1", "physlib x.phys", "# only a comment"]))
    elif choice == 10 and words[0] == "phys_collider" and words[4] == "triangle":
        words[5] = rng.choice(["-", "../up.obj", "/abs.obj", "a//b.obj", "ok.obj"])
    elif choice == 11:
        words[-1] = rng.choice(["1e", ".", "+", "x", "1e+"])
    if i < len(rows) and choice not in (0, 1, 5, 9):
        rows[i] = " ".join(words)


def main():
    lean, model, checker, temp = sys.argv[1:]
    rng = random.Random(91)
    cases = []
    for case in range(400):
        rows = list(BASE)
        for _ in range(case % 4):
            mutations(rows, rng)
        rng.shuffle(rows)
        sep = "\r\n" if case % 5 == 0 else "\n"
        text = "phys_version 1" + sep + sep.join(
            row + (" # note" if case % 7 == 0 else "") for row in rows) + sep
        path = Path(temp) / f"case{case:03}.phys"
        path.write_bytes(text.encode())
        cases.append((path, text))
    reference = subprocess.run([lean, "--run", model, *(p for p, _ in cases)],
                               capture_output=True, text=True, check=True)
    expected = reference.stdout.split("== ")[1:]
    assert len(expected) == len(cases), reference
    stats = [0, 0]
    for (path, text), lean_out in zip(cases, expected):
        status, canonical = lean_out.split("\n", 1)
        native = subprocess.run([checker, "--parse", path], capture_output=True, text=True)
        context = f"{path.name}:\n{text}\nC: {native}\nLean: {lean_out}"
        assert (native.returncode == 0) == (status == "accept"), context
        assert native.stdout == canonical, context
        stats[native.returncode == 0] += 1
    assert all(stats), stats
    print(f"phys lean differential: {stats[1]} accepted, {stats[0]} rejected")


if __name__ == "__main__":
    main()
