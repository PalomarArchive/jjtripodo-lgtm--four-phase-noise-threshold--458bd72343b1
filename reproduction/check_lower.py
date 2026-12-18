"""Exhaust the ternary subgroup witness with Python integers/Fractions only."""
from fractions import Fraction as F
from itertools import product

points = tuple(product(range(3), repeat=3))
zero = (0, 0, 0)

def weight4(x):
    counts = sorted(((0, *x).count(i) for i in range(3)), reverse=True)
    return {(4, 0, 0): 4, (3, 1, 0): 1, (2, 2, 0): 1,
            (2, 1, 1): -2}[tuple(counts)]

def p0(x):
    return F(3 * sum((0, *x).count(i)**2 for i in range(3)) - 16, 32)

dirs = tuple(x for x in points if x != zero and next(a for a in x if a) == 1)
assert len(dirs) == 13
for d in dirs:
    lines = {frozenset(tuple((a + k*b) % 3 for a, b in zip(x, d))
                       for k in range(3)) for x in points}
    assert len(lines) == 9 and all(len(line) == 3 for line in lines)
    score = F(sum(max(0, sum(map(weight4, line))) for line in lines), 4)
    assert score == F(3, 2), (d, score)
assert F(sum(map(weight4, points)), 4) == F(-3, 2)
assert sum(F(weight4(x), 4) * p0(x) for x in points) == F(15, 8)
assert F(sum(abs(weight4(x)) for x in points), 4) == F(21, 2)

# Exact checks for every pair-character matrix over F_3, including rank zero.
def dot(a, x):
    return sum(ai*xi for ai, xi in zip(a, x)) % 3
for a, b in product(points, repeat=2):
    fibers = {}
    for x in points:
        k = (dot(a, x), dot(b, x))
        fibers[k] = fibers.get(k, 0) + weight4(x)
    assert sum(max(0, v) for v in fibers.values()) <= 6
print("Pass: 27 points, 13 line directions, 729 pair-character matrices.")
print("Witness atom cap=3/2; mass=-3/2; P0 score=15/8; norm=21/2.")
