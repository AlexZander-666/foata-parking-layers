"""Load only the two sibling scripts; works under Python isolated mode."""
from importlib.util import spec_from_file_location, module_from_spec
from itertools import permutations, product
from pathlib import Path
import sys


def sibling(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    mod = module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


ref = sibling("check")
Layer = sibling("solver").Layer
for n in range(1, 6):
    r = range(1, n+1)
    expected = {}
    for a in product(r, repeat=n):
        p = ref.park(a)
        if p is not None and ref.park(ref.foata(a)) == ref.foata(p):
            expected.setdefault((p, ref.rank(a)), set()).add(a)
    size, occupied, tested = 0, 0, 0
    for p, pi in product(permutations(r), repeat=2):
        s = Layer.build(p, pi)
        assert s.rows == ref.layer(p, pi)
        out = list(s.words())
        exact = expected.get((p, pi), set())
        assert set(out) == exact and len(out) == len(exact) == s.count()
        assert s.least() == min(exact, default=None)
        assert [tuple(sorted(a)) for a in out] == sorted(tuple(sorted(a)) for a in exact)
        size += len(out)
        occupied += bool(out)
        tested += 1
    print("n", n, "pairs", tested, "nonempty", occupied, "total", size)
for bad in [((), ()), ((1, 1), (1, 2)), ((1,), (1, 2)), ((1, 2), (0, 1)),
            ((1, 2), (1, 3)), ((1,), (True,))]:
    try:
        Layer.build(*bad)
    except ValueError:
        continue
    raise AssertionError(bad)
print("PASS: exact sets, order, multiplicity, count, least, all rows, six invalid inputs")
