"""Independent check outside Lean: every reduced fraction p/q in (0, 1) with q < 120 escapes past 2.43 at the
complex place under the greedy Q-tick (same method and indexing as escape.py: exact rational coordinates in the
basis 1, Q, Q^2, Q^3; digits decided at 60 digits with a margin check). Prints the count and the latest first escape.
Usage: python3 fractions_q120.py
"""
from fractions import Fraction as F
from math import gcd
import mpmath as mp

mp.mp.dps = 60
roots = mp.polyroots([1, 0, 0, -1, -1], maxsteps=500, extraprec=500)
Q = max(mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf(10) ** -50)
sig = [r for r in roots if mp.im(r) > mp.mpf(10) ** -50][0]
pw = [mp.mpf(1), Q, Q ** 2, Q ** 3]
sp = [mp.mpc(1), sig, sig ** 2, sig ** 3]


def first_escape(p, q, limit=500):
    v = [F(p, q), F(0), F(0), F(0)]
    for k in range(limit):
        y = sum(mp.mpf(c.numerator) / c.denominator * s for c, s in zip(v, sp))
        if abs(y) > mp.mpf("2.43"):
            return k
        w = [v[3], v[0] + v[3], v[1], v[2]]
        qx = sum(mp.mpf(c.numerator) / c.denominator * s for c, s in zip(w, pw))
        assert abs(qx - mp.nint(qx)) > mp.mpf(10) ** -40, "digit too close to call"
        w[0] -= int(mp.floor(qx))
        v = w
    return None


count, worst = 0, (0, None)
for q in range(2, 120):
    for p in range(1, q):
        if gcd(p, q) != 1:
            continue
        k = first_escape(p, q)
        assert k is not None, (p, q)
        count += 1
        worst = max(worst, (k, (p, q)))
print(f"reduced p/q in (0, 1) with q < 120: {count}, all escape past 2.43; latest first escape k = {worst[0]} at {worst[1][0]}/{worst[1][1]}")
