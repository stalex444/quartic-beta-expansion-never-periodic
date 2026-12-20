# Usage: python3 run_mirror.py eps 0.0033 300   |   python3 run_mirror.py direct 5000 300
# Exact integer mirror of the Lean checker `run` (scale 2^P). Every quantity is an Int; x_j in [lo, hi]/2^P,
# conjugate y_j in the disk of centre (cr + i ci)/2^P and radius r/2^P. Branches on undetermined digits.
import mpmath as mp, sys
P = 64; U = 1 << P
mp.mp.dps = 60
roots = mp.polyroots([1,0,0,-1,-1], maxsteps=400, extraprec=400)
Qr = mp.re(max([r for r in roots if abs(mp.im(r)) < 1e-50], key=lambda r: mp.re(r)))
sg = [r for r in roots if mp.im(r) > 1e-40][0]
QL, QU = int(mp.floor(Qr*U)), int(mp.floor(Qr*U)) + 1          # QL/U < Q < QU/U
SR, SI = int(mp.nint(mp.re(sg)*U)), int(mp.nint(mp.im(sg)*U))   # |Re s - SR/U|, |Im s - SI/U| <= 1/U
SUN, SUD = 10634, 10000                                         # ||sigma|| < 1.0634
BN, BD = 243, 100                                               # escape threshold 2.43
def cdiv(a, b): return -((-a)//b)
stats = {"leaves": 0, "maxdepth": 0, "steps": 0}
def run(lo, hi, cr, ci, r, fuel, depth=0):
    stats["steps"] += 1
    # escaped:  |c| - r > 2.43   <=>  BD*|c| > BN*U + BD*r, checked squared with both sides >= 0
    rhs = BN*U + BD*r
    if BD*BD*(cr*cr + ci*ci) > rhs*rhs:
        stats["leaves"] += 1; stats["maxdepth"] = max(stats["maxdepth"], depth); return True
    if fuel == 0: return False
    ok = True
    can0 = QL*lo < U*U          # some x_j with Q x_j < 1
    can1 = QU*hi >= U*U         # some x_j with Q x_j >= 1
    err = 2*(abs(cr) + abs(ci)) // U + 4      # sigma approximation and rounding, in units of 1/U
    nr = cdiv(SUN*r, SUD) + err
    for d, can in ((0, can0), (1, can1)):
        if not can: continue
        if d == 0:
            h = min(hi, cdiv(U*U, QL)); l = lo
        else:
            l = max(lo, (U*U)//QU); h = hi
        nlo = max(0, (QL*l)//U - d*U); nhi = min(U, cdiv(QU*h, U) - d*U)
        ncr = (SR*cr - SI*ci)//U - d*U; nci = (SR*ci + SI*cr)//U
        ok = ok and run(nlo, nhi, ncr, nci, nr, fuel - 1, depth + 1)
        if not ok: return False
    return ok
mode = sys.argv[1]
if mode == "eps":
    eps = mp.mpf(sys.argv[2]); fuel = int(sys.argv[3])
    res = run(0, cdiv(2208*U, 10000), -U, 0, int(mp.ceil(eps*U)), fuel)
    print("eps run:", res, stats)
else:
    M = int(sys.argv[2]); fuel = int(sys.argv[3]); worst = 0; fails = []
    for m in range(2, M+1):
        stats.update(leaves=0, maxdepth=0, steps=0)
        lo, hi = U//m, cdiv(U, m)
        if not run(lo, hi, U//m, 0, 1, fuel): fails.append(m)
        worst = max(worst, stats["maxdepth"])
    print(f"direct m=2..{M}: fails={fails[:10]} ({len(fails)}) worst depth={worst}")
