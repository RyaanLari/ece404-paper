"""Exact omission error along the 38-site Markov path. Requires NumPy 2."""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, comb
from pathlib import Path

import numpy as np


def sign_array(n, edges):
    order = np.arange(2**n)
    parity = np.zeros_like(order, dtype=np.int8)
    for i in range(n):
        mask = sum(1 << (n-j-1) for a, j in edges if a == i)
        if mask:
            parity ^= (((order >> (n-i-1)) & 1) & np.bitwise_count(order & mask)).astype(np.int8)
    return 1-2*parity


def cross(n, cut, edges):
    lookup = np.zeros(1, dtype=int)
    for i in range(cut):
        mask = sum(1 << (n-j-1) for a, j in edges if a == i and j >= cut)
        lookup = np.stack([lookup, lookup ^ mask], axis=1).ravel()
    return lookup


def fwht(x):
    """Unnormalized real or complex Walsh transform along one axis."""
    size = 1
    while size < len(x):
        blocks = x.reshape(-1, 2, size)
        a = blocks[:, 0].copy()
        blocks[:, 0] += blocks[:, 1]
        blocks[:, 1] *= -1
        blocks[:, 1] += a
        size *= 2
    return x


def rank_binary(rows):
    basis = {}
    for row in rows:
        while row:
            b = row.bit_length()
            if b not in basis:
                basis[b] = row
                break
            row ^= basis[b]
    return len(basis)


def cut_rank(edges, cut):
    rows = [0] * cut
    for i, j in edges:
        if i < cut <= j:
            rows[i] ^= 1 << (j - cut)
    return rank_binary(rows)


def profile(n, edges):
    """Return sum of signs at each number of adjacent flips, in exact integers."""
    assert 2 <= n <= 38 and n % 2 == 0
    h = n // 2
    ls = sign_array(h, [(i, j) for i, j in edges if j < h])
    rs = sign_array(h, [(i-h, j-h) for i, j in edges if i >= h])
    masks = cross(n, h, edges)
    words = np.arange(1 << h)
    flips = np.bitwise_count((words ^ (words >> 1)) & ((1 << (h-1))-1))
    sums = np.zeros(n, dtype=np.int64)
    for first in (0, 1):
        # Charge the transition across the midpoint to the left half.
        left_count = flips + ((words & 1) ^ first)
        right = np.where(words >> (h-1) == first, rs, 0)
        for k in range(h):
            # The transform indexed by a left word's mask supplies the crossing sign.
            inner = fwht(np.where(flips == k, right, 0).astype(np.int64))
            np.add.at(sums, k + left_count, ls * inner[masks])
    return list(map(int, sums))


def value(a, t):
    return F(11, 100) * sum(x * t**k * (1-t)**(len(a)-1-k)
                           for k, x in enumerate(a))


def variations(a, sign):
    """Sign changes of (1+2u)^m * 100 * (C(u/(1+2u)) - sign/100)."""
    m = len(a)-1
    coeff = [11 * sum(a[k]*comb(m-k, j-k) for k in range(j+1))
             - sign * comb(m, j) * 2**j for j in range(m+1)]
    nonzero = [x > 0 for x in coeff if x]
    return sum(x != y for x, y in zip(nonzero, nonzero[1:]))


def bound(t):
    return F(11, 50) * 2**10 * (1-t) * (t*t + (1-t)**2)**18


def bracket(f):
    lo, hi = 0, 50_000_000
    def test(k):
        return f(F(k, 100_000_000)) > F(1, 100)

    assert test(lo) and not test(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if test(mid):
            lo = mid
        else:
            hi = mid
    return lo, hi


def validate():
    rng = np.random.default_rng(40452)
    for n in (2, 4, 6, 8, 10, 12):
        for _ in range(4):
            edges = [(i,j) for i,j in combinations(range(n), 2) if rng.integers(2)]
            brute = [0]*n
            for w in range(1 << n):
                x = [(w >> i) & 1 for i in range(n)]
                brute[sum(i != j for i,j in zip(x, x[1:]))] += (-1)**sum(
                    x[i]*x[j] for i,j in edges)
            assert profile(n, edges) == brute


if __name__ == '__main__':
    validate()
    src = Path(__file__).with_name('graph38.txt')
    edges = [tuple(map(int, row.split())) for row in src.read_text().splitlines()[1:]
             if row.strip()]
    assert len(set(edges)) == 342 and cut_rank(edges, 18) == 18
    # The paper gives the graph by 18 edge orbits.
    seeds = [(0, j) for j in (1,6,7,8,9,11,13,15,17,18,19,21,27,33)]
    seeds += [(1, j) for j in (9,11,15,19)]
    assert set(edges) == {tuple(sorted(((i+2*k)%38, (j+2*k)%38)))
                          for i, j in seeds for k in range(19)}
    assert all(sum(i in e for e in edges) % 2 for i in range(38))
    s = F(11, 50)
    eps = F(1, 100)
    p0 = F(999, 1000)**37
    assert s*(1-p0) < eps and s*(2*p0-1) > eps
    assert bound(F(3, 10)) < eps
    for r, minimum in [(14, 4080), (18, 65266)]:
        assert ceil((F(1, 2)-(eps/s)**2)*2**(r-1)) == minimum
    a = profile(38, edges)
    assert a[0] == 2 and sum(a) == 2**19
    assert (variations(a,1), variations(a,-1)) == (1,0)
    assert abs(value(a, F(1,2))) < eps
    assert bracket(lambda t: value(a,t)) == (5256839, 5256840)
    assert bracket(bound) == (29474235, 29474236)
    assert {sum(i in e for e in edges) for i in range(0,38,2)} == {17}
    assert {sum(i in e for e in edges) for i in range(1,38,2)} == {19}
    # Check the witness ordering in the width-search output.
    lines = Path(__file__).with_name('width38.txt').read_text().splitlines()
    order = list(map(int,next(line for line in lines if line.startswith('upper ')).split()[2:]))
    assert sorted(order) == list(range(38))
    renumber = sorted(tuple(sorted((order.index(i),order.index(j)))) for i,j in edges)
    assert max(cut_rank(renumber,k) for k in range(1,38)) == 14
    # The lower certificate for the order-independent bound is checked by width.cpp.
    def graph_sign(z):
        return (-1)**sum(((z>>i)&1)*((z>>j)&1) for i,j in edges)
    for z, expected in ((0,(1,1)),(1,(1,-1)),(3,(-1,-1))):
        signs = graph_sign(z),graph_sign(z^((1<<38)-1))
        assert signs == expected
        print('Mask', z, 'signs', signs, 'estimate', float(s*p0*sum(signs)/2))
    print("flip probability, signed mean, two-word bound, capped zero bound")
    for i in (1,50,100,250,300):
        t = F(i,1000)
        print(f"{float(t):.3f}  {float(value(a,t)):+.9f}  {float(s*(1-(1-t)**37)):.9f}  {float(min(s,bound(t))):.9f}")
    print("The twenty-four small exhaustive checks passed.")
    print('Signed counts by flips from 0 to 37:', a)
    print('Sign changes at +0.01 and -0.01:', variations(a, 1), variations(a, -1))
    print('Brackets in units of 1e-8:', bracket(lambda t: value(a,t)), bracket(bound))
