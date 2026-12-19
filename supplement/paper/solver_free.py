"""Exhaustive E8 cross-check in plain Python. See SAT-REPLAY.md for the argument.

Usage: python -I -B solver_free.py [path/to/e8.log]
The log supplies the list of examples. Expected outcomes are compared only
after recomputation. No CNF translation or SAT solver is used.
"""
import ast
from collections import Counter
from functools import cache
import math
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def points(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def powers(n):
    """Prime divisors and corresponding exact prime powers."""
    out = {}
    p = 2
    while n > 1:
        power = 1
        while n % p == 0:
            n //= p
            power *= p
        if power > 1:
            out[p] = power
        p += 1
    return out


def families(moduli, limit):
    """Yield (assignment, uncovered) up to translation, allowing omissions.

    Every retained row has a private point, and at most limit points are
    uncovered in one period of the full input. Assignment entries are
    pairs (modulus, incidence bitset).
    """
    N = math.lcm(*moduli)
    # Explicitly build each congruence by marking its points.
    masks = {m: [sum(1 << x for x in range(a, N, m)) for a in range(m)]
             for m in moduli}
    remaining = limit + sum(N // m for m in moduli)
    chosen = []

    def walk(i, free, single, period, remaining):
        if not free or i == len(moduli):
            if free.bit_count() <= limit:
                yield tuple(chosen), free
            return
        m = moduli[i]
        tail = remaining - N // m
        need = free.bit_count() - tail
        if need <= 0:
            yield from walk(i+1, free, single, period, tail)
        stride = math.gcd(period, m)
        # A translate of free by period has the same mask. A single
        # residue class modulo m therefore hits at most stride/m of free.
        if need * m > free.bit_count() * stride:
            return
        # Take the *last* complete residue system modulo stride. In a
        # tight branch, at least one of the first tail+1 uncovered points
        # must be hit. Restrict the choices accordingly.
        if tail + 1 < stride // 5:
            candidates = set()
            for j, x in enumerate(points(free)):
                a = x % m
                if a >= m - stride:
                    candidates.add(a)
                if j == tail:
                    break
        else:
            candidates = range(m - stride, m)
        for a in candidates:
            row = masks[m][a]
            new = free & row
            if not new or new.bit_count() < need:
                continue
            once = (single & ~row) | new
            if all(once & old for _, old in chosen):
                chosen.append((m, row))
                yield from walk(i+1, free ^ new, once, period * (m // stride), tail)
                chosen.pop()

    yield from walk(0, (1 << N) - 1, 0, 1, remaining)


@cache
def catalogue(U):
    L = math.lcm(*U)
    factors = powers(L)
    shapes = {p: set() for p in factors}
    for selected, holes in families(U, max(factors)):
        if len(selected) == len(U) or not holes:
            continue
        G = tuple(points(holes))
        for p in factors:
            step = L // p
            if all((x - G[0]) % step == 0 for x in G):
                # Count distinct shapes modulo translations in the fibre.
                key = min(tuple(sorted(((x - y) // step) % p for x in G)) for y in G)
                shapes[p].add(key)
    return shapes


def compute(D):
    U = set()
    full = []
    proper = 0
    for selected, uncovered in families(D, 0):
        assert not uncovered
        if len(selected) == len(D):
            full.append(selected)
        else:
            proper += 1
            U.update(m for m, _ in selected)
    assert full and U and len(U) < len(D)
    U = tuple(sorted(U))
    L = math.lcm(*U)
    factors = powers(L)
    widths = dict.fromkeys(factors, 0)
    for selected in full:
        H = (1 << L) - 1
        for m, row in selected:
            if m in U:
                H &= ~row
        assert H
        for p, q in factors.items():
            widths[p] = max(widths[p], len({x % q for x in points(H)}))
    shapes = catalogue(U)
    result = []
    for p, q in factors.items():
        target = min(map(len, shapes[p]), default=None)
        assert target is None or target > widths[p] >= 1
        result.append((p, target, q, len(full), widths[p]))
    return U, L, proper, result


def check(path):
    sizes = Counter()
    target_counts = Counter()
    memberships = full_count = proper_count = 0
    seen = set()
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    for index, line in enumerate(lines, start=1):
        head, *records = line.split(" | p=")
        parsed = re.fullmatch(
            r"k=(\d+) D=(\([0-9, ]+\)) \|U\|=(\d+) orphans=(\[[0-9, ]+\]) L=(\d+) singleton targets: \[\]",
            head)
        assert parsed, head
        D = ast.literal_eval(parsed[2])
        assert D == tuple(sorted(set(D))) and D[0] > 1 and D not in seen
        seen.add(D)
        print(f"{index:02} k={len(D)}", end=" ", flush=True)
        U, L, proper, result = compute(D)
        assert len(D) == int(parsed[1]) and len(U) == int(parsed[3]) == 11
        assert sorted(set(D) - set(U)) == ast.literal_eval(parsed[4])
        assert L == int(parsed[5])
        assert len(result) == len(records)
        for record, (p, target, q, count, width) in zip(records, result, strict=True):
            assert record == (f"{p}: least |G|>=2 target {target}, max #(H mod {q}) "
                              f"over {count} min assignments {width}"), record
            target_counts[target] += 1
        sizes[len(D)] += 1
        memberships += len(D)
        full_count += result[0][3]
        proper_count += proper
        print(f"L={L} proper={proper} p,target,q,sources,width={result}", flush=True)
    assert sizes == {12: 27, 13: 1, 14: 2, 15: 1, 16: 3}
    assert target_counts == {None: 54, 2: 44}
    assert memberships == 428 and full_count == 7392
    print(f"PASS {len(seen)} sets, {memberships} memberships, {full_count} full and "
          f"{proper_count} proper minimal assignment orbits")
    print(f"PASS {sum(target_counts.values())} set-prime pairs, "
          f"{target_counts[2]} minimum 2, {target_counts[None]} infeasible")


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit(__doc__)
    check(Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("e8.log"))
