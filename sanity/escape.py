"""Independent check outside Lean: the greedy Q-orbit of 1/m escapes at the complex place.

Q is the real root > 1 of x^4 = x + 1, sigma a non-real root. The orbit x_k of x_0 = 1/m under
T x = Q x - floor(Q x) is kept in exact rational coordinates in the basis 1, Q, Q^2, Q^3; each digit
d_k = floor(Q x_k) is decided at 120 digits with a margin check. y_k is the same coordinates
evaluated at sigma. If the orbit were eventually periodic, every |y_k| would be at most
1/(|sigma|(1 - |sigma|^-8)) < 2.43 (the digit rule: seven 0s follow every 1). The script reports
the first k with |y_k| > 2.43 for each m.
Usage: python3 escape.py [M]   (default M = 300)
"""
import sys
from fractions import Fraction as F
import mpmath as mp

mp.mp.dps = 120
roots = mp.polyroots([1, 0, 0, -1, -1], maxsteps=500, extraprec=500)
Q = max((mp.re(r) for r in roots if abs(mp.im(r)) < mp.mpf(10) ** -100))
sig = [r for r in roots if mp.im(r) > mp.mpf(10) ** -100][0]
B = 1 / (abs(sig) * (1 - abs(sig) ** -8))


def ev(v, t):
    return v[0] + v[1] * t + v[2] * t ** 2 + v[3] * t ** 3


def mulQ(v):  # Q * (a + bQ + cQ^2 + dQ^3) with Q^4 = Q + 1
    return (v[3], v[0] + v[3], v[1], v[2])


def first_escape(m, limit=2000):
    v = (F(1, m), F(0), F(0), F(0))
    for k in range(limit):
        y = ev([mp.mpf(c.numerator) / c.denominator for c in v], sig)
        if abs(y) > mp.mpf("2.43"):
            return k, y
        w = mulQ(v)
        qx = ev([mp.mpf(c.numerator) / c.denominator for c in w], Q)
        d = int(mp.floor(qx))
        assert abs(qx - mp.nint(qx)) > mp.mpf(10) ** -60, "digit too close to call"
        v = (w[0] - d, w[1], w[2], w[3])
    return None, None


M = int(sys.argv[1]) if len(sys.argv) > 1 else 300
print(f"|sigma| = {mp.nstr(abs(sig), 12)}, tail bound 1/(|sigma|(1-|sigma|^-8)) = {mp.nstr(B, 8)} < 2.43")
worst = (0, 0)
for m in range(2, M + 1):
    k, y = first_escape(m)
    assert k is not None, f"1/{m} did not escape"
    worst = max(worst, (k, m))
    if m <= 12:
        print(f"m = {m}: |y_k| > 2.43 first at k = {k} (|y_k| = {mp.nstr(abs(y), 6)})")
print(f"m = 2..{M}: every 1/m escapes; latest first escape k = {worst[0]} at m = {worst[1]}")
