"""Section 5. A witness for the first run, with one-based car and space labels."""
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import argparse
import json
import sys

spec = spec_from_file_location("parking_layers_solver", Path(__file__).with_name("solver.py"))
solver = module_from_spec(spec)
sys.modules[spec.name] = solver
spec.loader.exec_module(solver)


def witness(p, cars):
    """Return the greedy completion, or None when no input can realize this prefix."""
    p = tuple(p)
    if not p or any(type(x) is not int for x in p) or sorted(p) != list(range(1, len(p) + 1)):
        raise ValueError("outcome must permute 1,...,n with n positive")
    remaining = set(p)
    a = list(p)
    rows = solver.bounds(p)
    previous, value = 0, 0
    for i in cars:
        if type(i) is not int or i not in remaining:
            return None
        remaining.remove(i)
        lower, upper = rows[i - 1]
        x = max(lower, value + int(previous > i))
        if x > upper or any((p[j - 1], j) <= (x, i) for j in remaining):
            return None
        a[i - 1] = x
        previous, value = i, x
    return tuple(a)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("outcome", help="spaces in arrival order, comma-separated")
    parser.add_argument("cars", nargs="?", default="", help="car labels in rank order")
    args = parser.parse_args()
    try:
        result = witness(map(int, args.outcome.split(",")),
                         map(int, args.cars.split(",")) if args.cars else ())
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result))
