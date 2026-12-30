"""Targeted implementation tests. The proofs use none of these outputs."""
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location


def load(name):
    spec = spec_from_file_location(name, Path(__file__).with_name(name + ".py"))
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


ref = load("check")
tools = load("prefixes")
witness = tools.witness
assert witness((1,), ()) == (1,)
assert witness((1,2), (2,)) is None  # The unused key (1,1) cannot follow (1,2).
assert witness((1,2), (1,1)) is None
assert witness((1,2), (3,)) is None
assert witness((1,2), (1,2)) == (1,1)
assert witness((2,1), (2,)) == (2,1)
try:
    witness((2,2), ())
    raise AssertionError("invalid permutation accepted")
except ValueError:
    pass
digits = lambda s: tuple(map(int, s))
for a in (digits("1112"), digits("1211")):
    assert tuple(sorted(a)) == digits("1112")
    assert ref.park(ref.foata(a)) == ref.foata(ref.park(a))
assert ref.rank(digits("1112")) != ref.rank(digits("1211"))
p, pi = digits("12345"), digits("12534")
c = ref.inv(pi)
assert c == digits("12453") and ref.foata(pi) == digits("15234")
for size in range(len(p) + 1):
    w = witness(p, c[:size])
    assert ref.park(w) == p and ref.inv(ref.rank(w))[:size] == c[:size]
    assert all(w[j-1] == p[j-1] for j in c[size:])
# Section 4 derives this complete list from b4 < b5 <= 3.
survivors = []
for b in map(digits, ["11112", "11113", "11123", "11223", "12223"]):
    a = tuple(b[i-1] for i in pi)
    assert ref.rank(a) == pi and ref.park(a) == p
    if ref.park(ref.foata(a)) == ref.foata(p):
        survivors.append(a)
assert survivors == [digits("11211")] == list(tools.solver.Layer.build(p, pi).words())
assert witness(digits("123"), digits("132")) == digits("121")
assert tools.solver.Layer.build(digits("123"), digits("132")).count() == 0
print("PASS: strict keys, overlap, prefix witnesses, five to one, attainable empty layer")
