#!/usr/bin/env python3
"""Exact finite checks for the PPT state on C^3 tensor C^1524.

Requires Python 3.8 or newer, standard library only. The deductions from the
finite inequalities to arbitrary complex Schmidt-rank-two vectors are in the
paper. All data, including the polynomial coefficients, are generated here.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, gcd

if not __debug__:
    raise SystemExit("The certificate uses assertions. Run without -O or -OO.")

E = ((0, 0), (1, 0), (0, 1))
T = 10**26
ETA = Fraction(1, 10**12)
ALPHA = Fraction(94, 100)
DELTA = Fraction(1, 10000)
MU = 10**15


def add(p, q):
    return (p[0] + q[0], p[1] + q[1])


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def h(p):
    return (-sum(p), p[0], p[1])


def radius(p):
    return max(map(abs, h(p)))


def ball(r):
    axis = range(-r, r + 1)
    return [(a, b) for a in axis for b in axis if radius((a, b)) <= r]


J = ball(2)
U = [p for p in J if all(add(p, e) in J for e in E)]
FREE = sorted(set(J) - set(U), key=h, reverse=True)
PIVOTS = sorted(U, key=sum, reverse=True)


def local_geometry():
    """Check all row permutations and the slices used for two active rows."""
    assert (len(J), len(U)) == (19, 12)
    assert FREE == [(2, -2), (-2, 2), (2, -1), (-1, 2), (2, 0), (1, 1), (0, 2)]
    assert {sum(s) for s in U} == {-2, -1, 0, 1}
    assert set(ball(1)) <= set(U)
    assert {add(p, e) for p in U for e in E} == set(J)
    for perm in permutations(range(3)):
        origin, first, second = (E[k] for k in perm)
        a, b = sub(first, origin), sub(second, origin)

        def transform(s):
            return tuple(s[0] * a[i] + s[1] * b[i] for i in (0, 1))

        assert {transform(s) for s in J} == set(J)
        for s in J:
            assert tuple(h(transform(s))[i] for i in perm) == h(s)
        assert {sub(transform(p), origin) for p in U} == set(U)
        for p in U:
            q = sub(transform(p), origin)
            for i in range(3):
                assert transform(add(p, E[i])) == add(q, E[perm[i]])
    for row in (-1, 0, 1):
        sites = [p for p in J if p[1] == row]
        assert len(sites) == 5 - abs(row)
        assert [radius(p) for p in sites] == (
            [2, 1, 0, 1, 2] if row == 0 else [2, 1, 1, 2]
        )
        for p, q in zip(sites, sites[1:]):
            assert p in U and add(p, E[1]) == q


def geometry():
    """Enumerate the cells, global sites, and every pair at a shared site."""
    local_geometry()
    planes = {(2*a + 4*b, 2*a - 2*b): (a+b, a, 2*(a*a + a*b + b*b))
              for a, b in ball(6)}
    assert len(planes) == len(ball(6)) == 127

    def affine(c, s):
        x, y, offset = planes[c]
        return x*s[0] + y*s[1] - offset

    owners = defaultdict(list)
    columns = set()
    for c in planes:
        for s in J:
            owners[add(c, s)].append(c)
        for p in U:
            assert add(c, p) not in columns
            columns.add(add(c, p))
    assert len(columns) == 1524
    assert len(owners) == 1603
    assert set(owners) == {add(p, e) for p in columns for e in E}
    height, region = {}, {}
    contacts = Counter()
    for s, cells in owners.items():
        height[s] = max(affine(c, s) for c in planes)
        region[s] = radius(sub(s, cells[0]))
        assert all(affine(c, s) == height[s] for c in cells)
        assert all(radius(sub(s, c)) == region[s] for c in cells)
        assert len(cells) == 1 or region[s] == 2
        for c, d in combinations(cells, 2):
            # Allow either ordering. The difference modulo constants must
            # increase exactly the component normal to the shared side.
            diff = (0,) + sub(planes[d][:2], planes[c][:2])
            if diff.count(max(diff)) == 2:
                c, d = d, c
                diff = tuple(-v for v in diff)
            boost = [v - min(diff) for v in diff]
            assert sorted(boost) == [0, 0, 1]
            j = boost.index(1)
            assert h(sub(s, c))[j] == 2 and h(sub(s, d))[j] == -2
            contacts[j] += 1
    assert contacts == {0: 342, 1: 342, 2: 342}
    assert Counter(region.values()) == {0: 127, 1: 762, 2: 714}
    assert (min(height.values()), max(height.values())) == (0, 84)
    print("Geometry: 127 cells, 1524 columns, 127 + 762 + 714 = 1603 sites")
    return sorted(columns), height, region


def psd_rank(matrix):
    """Check PSD and return rank by positively scaled Schur complements."""
    assert matrix == list(map(list, zip(*matrix)))
    rank = 0
    while matrix:
        d = matrix[0][0]
        assert d >= 0
        if not d:
            assert not any(matrix[0])
            matrix = [row[1:] for row in matrix[1:]]
        else:
            rank += 1
            matrix = [[d*v - row[0]*u for u, v in zip(matrix[0][1:], row[1:])]
                      for row in matrix[1:]]
    return rank


def operators(columns, height, region):
    """Build R, transpose each nonzero entry, and check the witness blocks."""
    sites, blocks = defaultdict(list), defaultdict(list)
    for p in columns:
        for i, e in enumerate(E):
            sites[add(p, e)].append((i, p))
            blocks[sub(p, e)].append(i)
    assert set(sites) == set(height)
    assert sum(map(len, sites.values())) == sum(map(len, blocks.values())) == 4572

    partial = {}
    rank = negative = normalizer = 0
    pairing = Fraction(0)
    for s, indices in sites.items():
        d = len(indices)
        t = T**(2*height[s])
        assert 1 <= d <= 3 and t > 0
        # R_s = t J_d. Removing the common positive factor saves big integers.
        rank += psd_rank([[1]*d for _ in range(d)])
        normalizer += d*t
        w = (0, -ALPHA, 1)[region[s]] + DELTA
        u = w/(d*d*t) - Fraction(MU, d)
        # W_s = u J_d + MU I_d. The eigenvalue off the constant line is MU.
        assert MU > 0 and w != 0
        assert MU + d*u == w/(d*t)
        negative += int(MU + d*u < 0)
        # Store the exponent f for the value T^(2f) at each transposed entry.
        for i, p in indices:
            for j, q in indices:
                assert (j, p, i, q) not in partial
                partial[j, p, i, q] = height[s]
                pairing += t * (u + (MU if (i, p) == (j, q) else 0))
    assert rank == 1603 and normalizer > 0 and negative == 762
    assert sum(Fraction(len(indices)*T**(2*height[s]), normalizer)
               for s, indices in sites.items()) == 1
    assert len(partial) == 13404
    assert pairing == 714 - ALPHA*762 + DELTA*1603 == Fraction(-21197, 10000)
    assert pairing / normalizer < 0
    print("PSD: rank(R) = 1603, N = Tr(R) > 0, Tr(R/N) = 1")

    counts = Counter()
    pt_rank = 0
    for z, rows in blocks.items():
        def value(i, j):
            return height[add(add(z, E[i]), E[j])]

        def gap(i, j):
            return value(i, i) + value(j, j) - 2*value(i, j)

        for i in rows:
            for j in rows:
                key = (i, add(z, E[i]), j, add(z, E[j]))
                assert partial.pop(key) == value(i, j)
        gaps = tuple(sorted(gap(i, j) for i, j in combinations(rows, 2)))
        assert all(g in (0, 1) for g in gaps)
        # Multiply the normalized block by T to make every entry integral.
        matrix = [[T**(1 - gap(i, j)) for j in rows] for i in rows]
        r = psd_rank(matrix)
        counts[len(rows), gaps, r] += 1
        pt_rank += r
    assert not partial
    assert counts == {(1, (), 1): 78, (2, (0,), 1): 78,
                      (3, (0, 0, 0), 1): 762, (3, (0, 1, 1), 2): 684}
    assert pt_rank == 2286
    print("PPT: 4572 coordinates, blocks 78 + 78 + 762 + 684, rank(R^Gamma) = 2286")
    print("Witness: 762 negative eigenvalues, Tr(W R) = -21197/10000")
    print("Normalized pairing: Tr(W rho) = -21197/(10000 N) < 0")


def gram_coefficients():
    """Return G[i][j], the 7 by 7 coefficient of x^i y^j."""
    d = {s: [int(b == s) for b in FREE] for s in FREE}
    for p in PIVOTS:
        d[p] = [-x - y for x, y in zip(d[add(p, E[1])], d[add(p, E[2])])]
    G = [[[[0]*7 for _ in FREE] for _ in range(9)] for _ in range(9)]
    for s in J:
        weight = (0, -94, 100)[radius(s)]
        for k, a in enumerate(FREE):
            if d[s][k]:
                assert min(sub(a, s)) >= 0
            for l, b in enumerate(FREE):
                entry = weight*d[s][k]*d[s][l]
                if entry:
                    i, j = add(sub(a, s), sub(b, s))
                    assert 0 <= i <= 8 and 0 <= j <= 8
                    G[i][j][k][l] += entry
    return G


def lcm_binomials():
    value = 1
    for k in range(9):
        b = comb(8, k)
        value = value*b // gcd(value, b)
    return value


L = lcm_binomials()
SCALE = (8**8 * L)**2


def conversion(a):
    """Scaled monomial-to-Bernstein conversion on [a/8, (a+1)/8]."""
    def coefficient(r, i):
        return 8**(8-i) * sum(comb(i, k) * a**(i-k) * comb(r, k) * (L//comb(8, k))
                              for k in range(min(i, r) + 1))
    return [[coefficient(r, i) for i in range(9)] for r in range(9)]


def convert_axis(G, C):
    """Transform the first polynomial index, then swap the two indices."""
    result = []
    for j in range(9):
        current = []
        for row in C:
            terms = [(c, G[i][j]) for i, c in enumerate(row) if c]
            current.append([[sum(c*M[k][l] for c, M in terms) for l in range(7)]
                            for k in range(7)])
        result.append(current)
    return result


def interpolation_check(M, a, b):
    """Independently solve the recurrence at 9 x 9 rational nodes per box."""
    weights = [[comb(8, r)*i**r*(8-i)**(8-r) for r in range(9)] for i in range(9)]
    for i in range(9):
        x = 8*a + i
        along_y = [[sum(weights[i][r]*M[r][s][k][l] for r in range(9))
                    for k in range(7) for l in range(7)] for s in range(9)]
        for j in range(9):
            y = 8*b + j
            # The arguments are x/64, y/64. Four levels need scale 64^4.
            N = {s: [64**4 * int(s == t) for t in FREE] for s in FREE}
            for p in PIVOTS:
                right = N[(p[0]+1, p[1])]
                above = N[(p[0], p[1]+1)]
                row = [-x*v - y*w for v, w in zip(right, above)]
                assert all(v % 64 == 0 for v in row)
                N[p] = [v//64 for v in row]
            for k in range(7):
                for l in range(7):
                    u = sum(weights[j][s]*along_y[s][7*k+l] for s in range(9))
                    v = sum((100 if radius(p) == 2 else -94)*row[k]*row[l]
                            for p, row in N.items() if p != (0, 0))
                    assert u*64**8 == v*SCALE*8**16


def leading_minors(M):
    """Fraction-free symmetric elimination. Each pivot is a leading minor."""
    assert M == list(map(list, zip(*M)))
    old = 1
    while M:
        pivot = M[0][0]
        assert pivot > 0
        yield pivot
        reduced = []
        for row in M[1:]:
            new_row = []
            for u, v in zip(M[0][1:], row[1:]):
                q, remainder = divmod(pivot*v - row[0]*u, old)
                assert remainder == 0
                new_row.append(q)
            reduced.append(new_row)
        M, old = reduced, pivot


def local_bound():
    """Prove positivity using all coefficients, independently of node values."""
    G = gram_coefficients()
    assert L == 280 and SCALE == 22067638174115430400
    transforms = [conversion(a) for a in range(8)]
    count = 0
    minima = None
    for a, A in enumerate(transforms):
        first = convert_axis(G, A)
        for b, B in enumerate(transforms):
            net = convert_axis(first, B)
            interpolation_check(net, a, b)
            for row in net:
                for M in row:
                    minors = list(leading_minors(M))
                    assert len(minors) == 7
                    minima = minors if minima is None else list(map(min, minima, minors))
                    count += 1
    assert count == 5184
    floors = [m // SCALE**k for k, m in enumerate(minima, 1)]
    assert floors == [100, 10000, 316914, 31691446, 356577484, 4036757481, 33100794170], floors
    print("Bernstein: 64 boxes, 5184 positive definite matrices, 36288 positive minors")
    print("Floors of minimum scaled leading minors:", *floors)
    print("Conversion: the direct recurrence agrees at 81 exact nodes per box")


def witness_bound(height):
    """Verify the constants extending the local estimate to the whole space."""
    assert T*ETA**2 > 1 and 0 < ETA < 1
    assert (2**4 - 1)**2 * 19 < 100**2
    assert 100*ALPHA == 94
    # Deduct the error 127(200 Y r + 10000 r^2), keeping half of each
    # positive diagonal term. The cross term in the remainder is -2 b Y E.
    a = DELTA/2 - 127*(400*ETA + 80000*ETA**2)
    b = 127*200
    c = Fraction(MU, 2) - 127*80000
    assert a > Fraction(4, 10**5) and c > 4*10**14 and b == 25400
    assert a*c > b*b
    max_weight = T**(2*max(height.values()))
    assert max_weight == 10**4368
    margin = Fraction(1, 60000 * 10**4368)
    assert DELTA/2 >= 3*max_weight*margin and Fraction(MU, 2) >= margin
    print("2-block positivity: residual determinant > 0, lower bound ||X||_F^2/(60000*10^4368)")


def compression_check():
    """The 3 x 4 remark. Compare the two parameter-independent compressions."""
    # For the map formula take entries (3+i,3+j) in psi(E_{1+i,1+j}).
    def from_map(i, j):
        t = int(i == j)
        corner = [[2*t, -2*int((i, j) == (0, 1))], [-2*int((i, j) == (1, 0)), t]]
        return corner[i][j]

    # One-based indices in the transcription of the displayed Choi matrix.
    entries = {(3, 3): 2, (3, 8): -2, (8, 3): -2, (8, 8): 1}
    C = [[from_map(i, j) for j in (0, 1)] for i in (0, 1)]
    assert C == [[entries[i, j] for j in (3, 8)] for i in (3, 8)]
    assert C[0][0]*C[1][1] - C[0][1]*C[1][0] == -2
    # The two nonzero entries of z are at (1,3) and (2,4).
    z = [[0, 0, 1, 0], [0, 0, 0, 1], [0, 0, 0, 0]]
    gram = [[sum(a*b for a, b in zip(v, w)) for v in z] for w in z]
    assert psd_rank(gram) == 2
    assert sum(map(sum, C)) == -1
    print("3 x 4 remark: both compressions have determinant -2 and value -1")


def main():
    columns, height, region = geometry()
    operators(columns, height, region)
    local_bound()
    witness_bound(height)
    compression_check()
    print("PASS")


if __name__ == "__main__":
    main()
