from pathlib import Path

MODELS = Path(__file__).resolve().parents[3] / "models"


def flat(array) -> list:
    """Flatten an array to a list of Python scalars (numpy or memoryview)."""
    if hasattr(array, "tolist"):
        return array.tolist()
    return list(array)


def rows(array) -> list[tuple]:
    values = array.tolist() if hasattr(array, "tolist") else list(array)
    return [tuple(row) for row in values]


def non_empty(array) -> bool:
    return len(array) > 0
