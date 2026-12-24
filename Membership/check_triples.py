"""Tests for the three-term generator in Section 7 of the membership paper.

Run with python -B Membership/check_triples.py. Uses no files or dependencies.
The complete finite sets in the last test are algebraic models only. They do
not satisfy the strong-substructure hypotheses of the infinite construction.
"""

from itertools import combinations, permutations


def plus(dst, src, factor=1):
    for i, x in src.items():
        value = dst.get(i, 0) + factor * x
        if value:
            dst[i] = value
        else:
            dst.pop(i, None)
    return dst


def rank(rows, p):
    """Sparse elimination over the prime field. Keep independent rows only."""
    pivots = {}
    for row in rows:
        x = {i: a % p for i, a in row.items() if a % p}
        while x:
            pivot = min(x)
            if pivot not in pivots:
                u = pow(x[pivot], -1, p)
                pivots[pivot] = {i: a * u % p for i, a in x.items()}
                break
            u = x[pivot]
            for i, a in pivots[pivot].items():
                b = (x.get(i, 0) - a * u) % p
                if b:
                    x[i] = b
                else:
                    x.pop(i, None)
    return len(pivots)


def template(a, b, c, p, q):
    return {a | q: 1, b | p: 1, c | p | q: -1}


def push(row):
    acc = {}
    for clique, value in row.items():
        plus(acc, dict.fromkeys(clique, 1), value)
    return acc


def full_sizes():
    # Original configuration and every choice of the two alternatives.
    a, b, c, p, qt = [frozenset(range(l, h)) for l, h in
                      [(0, 92), (92, 184), (184, 256), (256, 276), (276, 297)]]
    row = a | b | c
    signed = {i: 1 if i < 184 else -1 for i in row}
    cases = 0
    for joined in (False, True):
        for x, y in combinations(sorted(qt), 2):
            q = qt - {x, y}
            left, right = a | q, c | p | q
            assert len(left) == len(right) == 111 and len(left & right) == 19
            miss = {v: a for v in p} | {v: b for v in qt}
            assert all(removed & (a | b) for removed in miss.values())
            if not joined:
                miss[x] = b | {y}
                miss[y] = b | {x}
            f = template(a, b, c, p, q | {x})
            g = template(a, b, c, p, q | {y})
            for u in (f, g):
                assert len(u) == 3 and sum(u.values()) == 1
                assert push(u) == signed
                for clique in u:
                    assert len(clique) == 112
                    assert all(not (miss[v] & clique) for v in clique - row)
            diff = plus(f.copy(), g, -1)
            assert diff == {left | {x}: 1, left | {y}: -1,
                            right | {x}: -1, right | {y}: 1}
            assert not push(diff)
            cases += 1
    # Two disjoint signed rows for the lower reduction. Test characteristic
    # zero before reducing modulo any prime, with separate exchange sets.
    lifts = 0
    for d in (2, 3, 5):
        lift = {}
        target = {}
        for x in range(256*d):
            y = x + 256*d
            s = 1 if x < 184*d else -1
            t = 512*d + 111*x
            common = frozenset(range(t, t+111))
            lift[common | {x}], lift[common | {y}] = s, -s
            target[x], target[y] = s, -s
        assert sum(lift.values()) == 0 and push(lift) == target
        lifts += len(lift)
    return cases, lifts


def small(n, level):
    # Sizes 2+2+1 and 1+1. Keep rows at prescribed signed red weight.
    whole = frozenset(range(n))
    red = frozenset(range(n//2))
    cliques = [frozenset(z) for z in combinations(range(n), 3)]
    codes = {c: i for i, c in enumerate(cliques)}
    rows, triples = [], []
    for pos in combinations(range(n), 4):
        for z in sorted(whole - set(pos)):
            row = {i: 1 for i in pos} | {z: -1}
            if sum(row.get(v, 0) for v in red) != level:
                continue
            rows.append(row)
            for a0 in combinations(pos, 2):
                if pos[0] not in a0:
                    continue
                a, b = frozenset(a0), frozenset(pos) - set(a0)
                for u, v in permutations(sorted(whole - set(row)), 2):
                    tri = template(a, b, frozenset([z]), {u}, {v})
                    assert sum(tri.values()) == 1 and push(tri) == row
                    triples.append({codes[c]: s for c, s in tri.items()})
    r0 = rows[0]
    diffs = [plus(row.copy(), r0, -1) for row in rows]
    proj = [plus(dict.fromkeys(c, 1), r0, -1) for c in cliques]
    for p in (2, 3, 5, 7):
        dim = rank(triples, p)
        qdim = rank(diffs + proj, p) - rank(diffs, p)
        assert qdim == 1
        # The triples are always contained in the proposed preimage, by push.
        # At n=7 every template exhausts the set, so no spare alternative exists.
        gap = len(cliques) - dim - qdim
        assert gap == ((4, 1, 1)[level] if n == 7 else 0)
    return len(triples), gap


def main():
    checks, lifts = full_sizes()
    print(f"full sizes: {checks} exchanges, {lifts} signed lift terms")
    for n in (7, 8, 9):
        runs = [small(n, level) for level in range(3)]
        count = sum(z for z, _ in runs)
        print(f"n={n}, {count} triples, gaps by red weight: {[g for _, g in runs]}")
    print("PASS: integer identities and 36 prime-field rank comparisons")


if __name__ == "__main__":
    main()
