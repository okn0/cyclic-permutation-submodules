"""Finite tests of the incidence argument, with deliberately rescaled blocks.

Small graphs do not instantiate the large numerical constants of the paper.
Use python -B Membership/check_incidence.py. No input, output files or dependencies.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

def block(top, start):
    """K(4,4) with two black vertices merged, sharing its large row."""
    points = tuple(top) + tuple(range(start, start + 8))
    stars = (frozenset(top), frozenset(points[8:12]), frozenset(points[12:]),
             *(frozenset(points[j::4]) for j in range(4)))
    signs = (1, 1, 1, -1, -1, -1, -1)
    assert len(set(points)) == 16 and len(set(stars)) == 7
    assert all(sum(y for r, y in zip(stars, signs) if x in r) == 0 for x in points)
    return stars, signs

def eliminate(rows, rhs, p):
    # Sparse column elimination with a tracked solution vector.
    basis, ker = {}, []
    def add(v, w, k):
        for x, a in w.items():
            v[x] = (v.get(x, 0) + k*a) % p
            if not v[x]:
                del v[x]
    def reduce(v, w):
        while v and (i := min(v)) in basis:
            r, s = basis[i]
            k = -v[i]
            add(v, r, k)
            add(w, s, k)
    for j, row in enumerate(rows):
        a, b = dict.fromkeys(row, 1), {j: 1}
        reduce(a, b)
        if a:
            x = min(a)
            z = pow(a[x], -1, p)
            basis[x] = ({i: v*z%p for i,v in a.items()}, {i: v*z%p for i,v in b.items()})
        else:
            ker.append(b)
    a, b = {x: y%p for x,y in rhs.items() if y%p}, {}
    reduce(a,b)
    return ker, None if a else {i: (-v)%p for i,v in b.items()}

def vectors(rows, rhs, p):
    ker, w = eliminate(rows, rhs, p)
    if w is None:
        return
    for choice in product(range(p), repeat=len(ker)):
        a = tuple((w.get(i, 0)+sum(z*t.get(i, 0) for z,t in zip(choice,ker)))%p
                  for i in range(len(rows)))
        assert all(sum(c for r,c in zip(rows,a) if x in r)%p == rhs.get(x, 0)%p
                   for x in set(rhs).union(*rows))
        yield a

def coefficient_checks():
    # Three blocks at one target. Another block shares an ordinary star with
    # the first block. The last target is inactive and shares four points.
    top = frozenset(range(8))
    blocks = [block(range(8), 8*i) for i in range(1,4)]
    blocks.append(block([*range(8,12), *range(32,36)],36))
    extra = frozenset([*range(4), *range(44,48)])
    active = {r[0] for r,sg in blocks}
    # Also overlap the ordinary row of a block as an ordinary row in a fifth.
    blocks.append(block(range(48,56),8))
    active.add(blocks[-1][0][0])
    ordinary = sorted({row for r,_ in blocks for row in r[1:]}, key=sorted)
    full = ordinary + sorted(active, key=sorted) + [extra]
    count = 0
    for p in (2,3,5,7):
        ker, _ = eliminate(full, {}, p)
        assert len(ker) == len(blocks)
        assert eliminate(ordinary, dict.fromkeys(extra,1),p)[1] is None
        for target in active:
            actual = [frozenset(r for r,c in zip(ordinary,v) if c)
                      for v in vectors(ordinary,dict.fromkeys(target,1),p)]
            count += len(actual)
            assert min(map(len,actual)) == 6
            assert {a for a in actual if len(a)==6} == {
                frozenset(r[1:]) for r,_ in blocks if r[0]==target}
        # Check all right sides on the target for the smaller fields, and
        # the subspace rank directly in all four fields.
        away = [r-top for r in ordinary]
        assert len(eliminate(away,{},p)[0]) == len(eliminate(ordinary,{},p)[0])+1
        if p <= 3:
            for a in product(range(p),repeat=len(top)):
                present = eliminate(ordinary,dict(enumerate(a)),p)[1] is not None
                assert present == (len(set(a)) == 1)
                count += 1
    return count

def classes():
    # Every colouring of the seven contracted nodes for several fields.
    rows, signs = block(range(8),8)
    count = 0
    edges = [tuple(i for i,r in enumerate(rows) if x in r) for x in range(16)]
    for p in (2,3,5):
        for coeff in product(range(p),repeat=len(rows)):
            levels = [(a*t)%p for a,t in zip(coeff,signs)]
            cost = [sum(len(r)//2 for r,u in zip(rows,levels) if u==i) for i in range(p)]
            if max(cost) > cost[0]:
                continue
            boundary = sum(levels[i]!=levels[j] for i,j in edges)
            cuts = [sum((levels[i]==z)!=(levels[j]==z) for i,j in edges) for z in range(1,p)]
            assert sum(cuts) <= 2*boundary
            assert all(2*cost[z] <= 2*cuts[z-1] for z in range(1,p))
            assert sum(cost[1:]) <= 2*boundary
            count += 1
    return count

def subsets(n):
    return [frozenset(j for j in range(n) if (i>>j)&1) for i in range(1<<n)]

def overlap():
    # Independent implementation of the definition using all subfamilies.
    # Instances are small set systems, not line graphs.
    rng = Random(9918)
    counts = Counter()
    for _ in range(64):
        n, k = rng.randint(3,7), rng.randint(1,5)
        sets = subsets(n)
        pool = [a for a in sets if len(a)>=2]
        blocks = rng.sample(pool, min(len(pool), k))
        b = [rng.randint(0,len(h)-1) for h in blocks]
        def preclosed(x):
            outside = [i for i,h in enumerate(blocks) if not h<=x]
            for j in range(1,len(outside)+1):
                for fam in combinations(outside,j):
                    if not any(len(blocks[i] & x.union(*(blocks[t] for t in fam if t!=i)))<=b[i]
                               for i in fam):
                        return False
            return True
        closed = [x for x in sets if preclosed(x)]
        for x in sets:
            y = frozenset.intersection(*(a for a in closed if x<=a))
            assert y in closed
            fam = [i for i,h in enumerate(blocks) if h<=y and not h<=x]
            s = x
            overlap_sum = 0
            for i in fam:
                others = x.union(*(blocks[t] for t in fam if t!=i))
                assert len(blocks[i]&others)>b[i]
                overlap_sum += len(s&blocks[i])
                s |= blocks[i]
            assert s == y
            assert sum(b[i] for i in fam) <= 2*overlap_sum
            counts["seed"] += 1
            counts["grew"] += bool(fam)
    return dict(counts)

def constants():
    # Exact elementary inequalities underlying the existence estimate.
    D = 256
    assert (6**40 * 60**D * 21**(19*D) * 2**(40*40)) < 40**(19*D)
    for t in (2,3,8,16,63,200):
        m = 2**(1000*t)
        N = D*m
        b = N//2**18
        assert m > D**3*2 and m > t*D**2
        assert D*t+12*b*D < N
        assert D*t//2 < N.bit_length() and N.bit_length()*10000 < b

if __name__ == "__main__":
    constants()
    print("coefficient checks",coefficient_checks())
    print("minimum colourings",classes())
    print("preclosure",overlap())
