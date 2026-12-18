"""Exact verifier for both certificates. Python 3.9+, standard library only.

Run python verify.py from any directory. Entries of each output polynomial
are indexed by ordinary powers (A), or by sorted tuples of variable indices
(B). No floating point computation and no assumptions about the optimizer.
"""
from collections import defaultdict
from itertools import combinations_with_replacement as multisets, permutations, product
from pathlib import Path
import json


def require(ok, *where):
    if not ok:
        raise ValueError(where)


def read(name):
    def reject(s):
        raise ValueError(s)
    return json.loads(Path(__file__).with_name(name + '.json').read_text('utf8'),
                      parse_float=reject, parse_constant=reject)


def pairs(k):
    return [(i, j) for j in range(k) for i in range(j)]


def code(p, base):
    n = 0
    for digit in reversed(p):
        n = base*n + digit
    return n


def matrix(k, p):
    a = [[0]*k for _ in range(k)]
    for (i, j), v in zip(pairs(k), p):
        a[i][j] = a[j][i] = v
    return a


def cross(a, i, j, u, v):
    return sum(a[x][y] > 0 for x in (i, j) for y in (u, v)) >= 3


def gram(rows, size):
    g = [[0]*size for _ in range(size)]
    for w, v in rows:
        require(type(w) is int and w >= 0 and len(v) == size)
        require(all(type(x) is int for x in v))
        for i, x in enumerate(v):
            for j, y in enumerate(v):
                g[i][j] += w*x*y
    return g


def orbits(k, base, score, length, legal=lambda a: True):
    edges = pairs(k)
    moves = [[edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges]
             for p in permutations(range(k))]
    seen = set()
    total = kept = count = 0
    for p in product(range(base), repeat=len(edges)):
        if p in seen:
            continue
        orbit = {tuple(p[i] for i in m) for m in moves}
        seen.update(orbit)
        total += 1
        if not legal(matrix(k, p)):
            continue
        kept += 1
        count += len(orbit)
        row = [0]*length
        for q in orbit:
            score(k, q, matrix(k, q), row)
        # Each distinct labeling occurs equally often in the full sum.
        require(min(row) >= int(k == 1), k, p, row)
        if k == 1:
            print('  minimum singleton coefficient', min(row))
    require(len(seen) == base**len(edges))
    print(f'  k={k}  orbits={kept}/{total}  labelings={count}/{len(seen)}')


def certificate_a():
    data = read('diaf')
    scale = data['scale']
    require(type(scale) is int and scale > 0)
    deg, hit, sq = (defaultdict(list) for _ in range(3))
    for kind, table in [('D', deg), ('H', hit)]:
        for k, j, p, w in data[kind]:
            require(all(type(x) is int for x in (k, j, p, w)))
            require(0 <= p < 3**len(pairs(k)) and w >= 0)
            if kind == 'D':
                require(1 <= k <= 4 and 0 <= j <= 5-k)
            else:
                require(k in (2, 3) and p % 3 == 2 and 0 <= j <= 4-k)
            table[k, p].append((j, w))
    for p, j, rows in data['P']:
        require(0 <= p < 27 and j in (0, 1))
        sq[p].append((j, gram(rows, 27)))

    # Bound on the one-point remainder, in powers of z=d-4.
    gap = [0]*5
    for i, j, k, l in product(range(2), repeat=4):
        gap[i+j+k+l] += scale*(1802, 433)[i]*(198, 67)[j]*(5, 1)[k]*(5, 1)[l]
    for j, w in deg[1, 0]:
        gap[j] -= 250000*w
    print('A  price coefficients', gap)
    require(min(gap) > 0)

    def score(k, p, a, row):
        # The root occupies the first r positions.
        root = lambda r: code(p[:r*(r-1)//2], 3)
        for j, w in deg[k, root(k)]:
            row[j] += w*(sum(x > 0 for x in a[0])-4)
            row[j+1] -= w
        for j, w in deg[k-1, root(k-1)]:
            row[j] += w*(a[0][-1] > 0)

        for j, w in hit[k, root(k)]:
            row[j] += w*(20 - (2*a[2].count(2) if k == 3 else 0))
            row[j+1] += 9*w
            row[j+2] += w
        for j, w in hit[k-1, root(k-1)]:
            b = (a[-1][0] == 2) + (a[-1][1] == 2)
            b += k == 4 and a[2][3] == 2 and cross(a, 0, 1, 2, 3)
            row[j] -= 2*w*b
        if k >= 4 and p[-1] == 2 and cross(a, 0, 1, k-2, k-1):
            for j, w in hit[k-2, root(k-2)]:
                row[j] -= w

        if k >= 4:
            x = code(p[3:6], 3)
            y = x if k == 4 else code(p[6:9], 3)
            for j, g in sq[root(3)]:
                row[j] -= g[x][y]
        cost = 0
        if (k == 4 and a[1][2] == a[2][3] == 2 and a[0][1] > 0
                and a[0][2] == a[0][3] == 0):
            cost = 4
        if (k == 5 and a[1][2] == a[3][4] == 2 and (a[0][1] or a[0][2])
                and a[0][3] == a[0][4] == 0 and cross(a, 1, 2, 3, 4)):
            cost = 1
        row[0] -= 4*scale*cost
        row[1] -= scale*cost

    for k in range(2, 6):
        orbits(k, 3, score, 7-k)

def legal_b(a):
    for i, j in pairs(len(a)):
        if a[i][j] != 3:
            continue
        rest = [x for x in range(len(a)) if x not in (i, j)]
        if any(a[i][x] == a[j][x] == 0 for x in rest):
            return False
        if len(rest) == 2:
            u, v = rest
            if a[u][v] >= 2 and not cross(a, i, j, u, v):
                return False
    return True


def certificate_b(region):
    print('B  region', region)
    data = read('diat' + str(region))
    N, Z, d = data['N'], data['Z'], data['A']
    require((N, Z) == [([10, 12, 12], [0, 0, 2]),
                       ([12, 12, 15], [0, 2, 0]),
                       ([12, 15, 15], [2, 0, 2])][region])
    require(d == [10-x for x in Z])
    basis = {k: list(multisets(range(3), 5-k)) for k in range(1, 5)}
    base = defaultdict(lambda: defaultdict(int))
    ext, sq = defaultdict(list), defaultdict(list)
    for kind, k, p, j, w in data['W']:
        require(kind in ('N', 'B', 'I', 'H', 'C', 'M'))
        require(all(type(x) is int for x in (k, p, j, w)))
        require(kind == 'N' or w >= 0)
        require(kind != 'C' or region == 0)
        q = 1 if kind in ('N', 'B', 'I') else 2
        require(1 <= k <= 4-q and 0 <= p < 4**len(pairs(k)))
        require(0 <= j < len(basis[k+q]))
        ext[k, p, q].append((kind, j, w))
        # Expand the part containing the parameters D,n,Z.
        for indices in product(range(3), repeat=q):
            i, u = indices[0], indices[-1]
            factor = {'N': -N[i], 'B': -10, 'I': Z[i],
                      'H': -9*d[i]*10, 'C': -320*10*N[u]+43*d[i]*10,
                      'M': 3*(433*d[i]+70*Z[i])*10}[kind]
            mon = tuple(sorted(indices + basis[k+q][j]))
            base[k, p][basis[k].index(mon)] += w*factor
    for k, p, j, rows in data['P']:
        require(k in (1, 2) and 0 <= p < 4**len(pairs(k)))
        require(0 <= j < len(basis[k+2]))
        sq[k, p].append((j, gram(rows, 4**k)))

    def score(k, p, a, row):
        root = lambda r: code(p[:r*(r-1)//2], 4)
        for j, value in base.get((k, root(k)), {}).items():
            row[j] += value
        if k >= 2:
            v = a[0][-1]
            for kind, j, w in ext[k-1, root(k-1), 1]:
                row[j] += w*{'N': 1, 'B': v > 0, 'I': -(v == 1)}[kind]
        if k >= 3:
            r = k-2
            v = a[-2][-1]
            for kind, j, w in ext[r, root(r), 2]:
                row[j] += w*{'H': 8*(v >= 2), 'C': 320*(v > 0),
                             'M': -500*v*(v >= 2)}[kind]
            x, y = (code(a[i][:r], 4) for i in (r, r+1))
            for j, g in sq[r, root(r)]:
                row[j] -= g[x][y]

    # Impossible patterns are omitted, so the JSON penalties are unnecessary.
    for k in range(1, 5):
        orbits(k, 4, score, len(basis[k]), legal_b)


if __name__ == '__main__':
    certificate_a()
    for region in range(3):
        certificate_b(region)
    print('PASS: both exact certificates')
