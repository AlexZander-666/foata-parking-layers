"""Static fixed-layer solver. All external indices start at 1.

Example: python3 -IB solver.py 1,2,3,4 1,4,2,3 --generate
The only Foata calls are on the two input permutations. No parking oracle is used.
"""
import argparse
import json
from dataclasses import dataclass
from itertools import accumulate


def inverse(s):
    pos = [0] * len(s)
    for i, x in enumerate(s, 1):
        pos[x - 1] = i
    return tuple(pos)


def transform(s):
    prefix = []
    for x in s:
        if prefix:
            left = 0
            use_small = prefix[-1] <= x
            rotated = []
            for right, v in enumerate(prefix):
                if (v <= x) == use_small:
                    rotated.append(v)
                    rotated.extend(prefix[left:right])
                    left = right + 1
            prefix = rotated
        prefix.append(x)
    return tuple(prefix)


def bounds(s):
    occupants = inverse(s)
    out = []
    for car, upper in enumerate(s, 1):
        lower = upper
        while lower > 1 and occupants[lower - 2] < car:
            lower -= 1
        out.append((lower, upper))
    return out


@dataclass(frozen=True)
class Layer:
    p: tuple
    pi: tuple
    q: tuple
    rho: tuple
    # Rows contain (lower, upper, strict increment from the previous rank).
    rows: tuple

    @classmethod
    def build(cls, p, pi):
        p, pi = tuple(p), tuple(pi)
        expected = list(range(1, len(p) + 1))
        if not p or any(type(x) is not int for x in p + pi) or any(
                sorted(s) != expected for s in (p, pi)):
            raise ValueError("p and pi must both permute 1,...,n with the same n >= 1")
        q, rho = transform(p), transform(pi)
        old, new = bounds(p), bounds(q)
        c = inverse(pi)
        rows = []
        for r, (i, j) in enumerate(zip(c, inverse(rho))):
            l1, u1 = old[i - 1]
            l2, u2 = new[j - 1]
            rows.append((max(l1, l2), min(u1, u2), int(r > 0 and c[r - 1] > i)))
        return cls(p, pi, q, rho, tuple(rows))

    def decode(self, values):
        return tuple(values[r - 1] for r in self.pi)

    def least(self):
        values = []
        last = 0
        for lower, upper, d in self.rows:
            last = max(lower, last + d)
            if last > upper:
                return None
            values.append(last)
        return self.decode(values)

    def count(self):
        n = len(self.p)
        previous = [1] + [0] * n
        for lower, upper, d in self.rows:
            prefix = list(accumulate(previous))
            current = [0] * (n + 1)
            for value in range(lower, upper + 1):
                current[value] = prefix[value - d]
            previous = current
        return sum(previous)

    def words(self):
        # Iterative depth-first traversal. The cap at r ensures the suffix can be filled.
        n = len(self.p)
        cap = [row[1] for row in self.rows]
        for r in range(n - 2, -1, -1):
            cap[r] = min(cap[r], cap[r + 1] - self.rows[r + 1][2])
        if any(row[0] > hi for row, hi in zip(self.rows, cap)):
            return
        values = [0] * n
        r = 0
        values[0] = self.rows[0][0]
        while r >= 0:
            if values[r] > cap[r]:
                r -= 1
                if r >= 0:
                    values[r] += 1
            elif r + 1 == n:
                yield self.decode(values)
                values[r] += 1
            else:
                r += 1
                lower, _, d = self.rows[r]
                values[r] = max(lower, values[r - 1] + d)


def decimal_count(number):
    """Exact nonnegative decimal output, independent of the interpreter digit cap."""
    if number < 0:
        raise ValueError("negative count")
    chunks = []
    while number >= 10**9:
        number, tail = divmod(number, 10**9)
        chunks.append(f"{tail:09d}")
    return str(number) + "".join(reversed(chunks))


def summary(layer):
    data = dict(q=layer.q, rho=layer.rho, rows=layer.rows, least=layer.least())
    return json.dumps(data)[:-1] + ', "count": ' + decimal_count(layer.count()) + '}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", help="car-to-space permutation, comma-separated")
    parser.add_argument("pi", help="stable ranks, comma-separated")
    parser.add_argument("--generate", action="store_true", help="emit all words as JSON lines")
    args = parser.parse_args()
    try:
        layer = Layer.build(map(int, args.p.split(",")), map(int, args.pi.split(",")))
    except ValueError as exc:
        parser.error(str(exc))
    print(summary(layer), flush=True)
    if args.generate:
        for a in layer.words():
            print(json.dumps(a))


if __name__ == "__main__":
    main()
