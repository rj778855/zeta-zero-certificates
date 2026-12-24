"""Best tail bounds P(m0 >= r) <= E[p(X)] from raw moments of X >= m0 >= 0.

Certificate shape: p(x) = x^e * prod (x - a_i)^2 / (r^e * prod (r - a_i)^2), a_i <= r.
p >= 0 on [0, inf) and p >= 1 on [r, inf) because every factor is nonneg and
nondecreasing for x >= r.  (Checked in Lean by one generic theorem.)
lp_floor() solves the full moment LP (any polynomial nonneg on [0,inf), >= 1 on
[r,inf)) on a grid: the best bound these moments can give, used as an optimality check.
"""
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize, linprog


def poly_from_roots(e, roots, one):
    p = [one * 0] * e + [one]
    for a in roots:
        q = [a * a, -2 * a, one]
        r = [one * 0] * (len(p) + 2)
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                r[i + j] += x * y
        p = r
    return p


def bound_value(e, roots, r, m, one):
    p = poly_from_roots(e, roots, one)
    if len(p) > len(m):
        return None
    num = sum(c * m[k] for k, c in enumerate(p))
    den = r ** e
    for a in roots:
        den *= (r - a) ** 2
    return num / den


def best_product(m, r, starts=24, seed=0):
    """Search all shapes (e, k) with e + 2k <= deg; return best float bound and roots."""
    n = len(m) - 1
    mf = [float(x) for x in m]; rf = float(r)
    rng = np.random.default_rng(seed)
    best = (float("inf"), None, None)
    for e in (0, 1):
        for k in range(0, (n - e) // 2 + 1):
            if e + 2 * k == 0:
                continue
            if k == 0:
                v = bound_value(e, [], rf, mf, 1.0)
                if v is not None and v < best[0]:
                    best = (v, e, [])
                continue

            def f(t):
                roots = [rf - np.log1p(np.exp(x)) for x in t]
                v = bound_value(e, roots, rf, mf, 1.0)
                return v if v is not None and np.isfinite(v) else 1e9
            for _ in range(starts):
                t0 = rng.normal(0.0, 1.5, size=k)
                res = minimize(f, t0, method="Nelder-Mead", options={"xatol": 1e-10, "fatol": 1e-14, "maxiter": 4000})
                if res.fun < best[0]:
                    best = (res.fun, e, [rf - float(np.log1p(np.exp(x))) for x in res.x])
    return best


def exact_certificate(m, r, e, roots, denom=10 ** 5):
    """Round roots to rationals (<= r), return exact bound as Fraction."""
    rr = [min(F(a).limit_denominator(denom), F(r)) for a in roots]
    return bound_value(e, rr, F(r), m, F(1)), rr


def lp_floor(m, r, xmax_factor=8.0, npts=4000):
    """Grid LP: min sum c_k m_k s.t. sum c_k x^k >= 1[x >= r] on grid (scaled x/r)."""
    n = len(m) - 1; rf = float(r)
    xs = np.linspace(0, xmax_factor, npts)  # in units of r
    A = np.vstack([xs ** k for k in range(n + 1)]).T  # p(x) = sum d_k (x/r)^k
    b = (xs >= 1.0).astype(float)
    c = np.array([float(m[k]) / rf ** k for k in range(n + 1)])
    res = linprog(c, A_ub=-A, b_ub=-b, bounds=[(None, None)] * (n + 1), method="highs")
    return res.fun if res.status == 0 else None


def ceil_sig(x, digits=4):
    """Smallest decimal with `digits` significant figures strictly above Fraction x."""
    from decimal import Decimal, ROUND_CEILING, getcontext
    getcontext().prec = 50
    d = Decimal(x.numerator) / Decimal(x.denominator)
    q = Decimal(1).scaleb(d.adjusted() - digits + 1)
    c = d.quantize(q, rounding=ROUND_CEILING)
    if F(str(c)) <= x:
        c += q
    return format(c, 'f')


if __name__ == "__main__":
    from cumulants import cumulants, raw_moments
    for s, label in ((1, "SO+"), (-1, "USp")):
        k = cumulants(F(1, 2), [F(1)], 4, s); m = raw_moments(k)
        for r in (4, 6):
            v, e, roots = best_product(m, r)
            ex, rr = exact_certificate(m, r, e, roots)
            print(label, "sigma=1/2 n=4 r=%d" % r, "product=%.6f" % v, "exact<", ceil_sig(ex), "e=", e,
                  "roots=", [str(a) for a in rr], "LP floor=%.6f" % lp_floor(m, r))
