"""Compare the pruned enumeration with all residue tuples on small inputs."""
import itertools
from collections import Counter
import math
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
families = run_path(str(Path(__file__).with_name("solver_free.py")))["families"]


def canonical(pairs):
    pairs = tuple(sorted(pairs))
    period = math.lcm(*(m for m, _ in pairs))
    return min(tuple((m, (a+t) % m) for m, a in pairs) for t in range(period))


def direct(D):
    period = set(range(math.lcm(*D)))
    output = {}
    for data in itertools.product(*(range(-1, d) for d in D)):
        pairs = [(m, a) for m, a in zip(D, data) if a >= 0]
        rows = [{x for x in period if x % m == a} for m, a in pairs]
        if all(r - set().union(*rows[:i], *rows[i+1:]) for i, r in enumerate(rows)):
            output[canonical(pairs)] = len(period - set().union(*rows))
    return output


for D in ((2, 3, 4, 5, 6), (2, 3, 6, 9, 12), (2, 3, 4, 6, 8, 12),
          (2, 4, 8, 16, 24), (2, 3, 5, 10, 15)):
    expected = direct(D)
    for order in (D, D[::-1]):
        for limit in (0, 1, 5, math.lcm(*D)):
            actual = Counter()
            for assignment, free in families(order, limit):
                residues = [(m, (r & -r).bit_length() - 1) for m, r in assignment]
                key = canonical(residues)
                assert free.bit_count() == expected[key]
                actual[key] += 1
            assert actual == Counter(key for key, n in expected.items() if n <= limit)
    print(D, math.prod(d + 1 for d in D), "tuples,", len(expected), "irredundant orbits PASS")
