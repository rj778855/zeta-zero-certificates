"""Exact Katz-Sarnak cumulants of D1 = sum phi(gamma log c / 2pi) for even test
functions phi >= 0 with phi_hat = g * g~ supported in [-sigma, sigma].

Formula (Hughes-Rudnick / Soshnikov signed simplex, valid for n*sigma <= 2):
  kappa_1 = phi_hat(0) + (s/2) * int_{-1}^{1} phi_hat
  kappa_2 = 2 int |u| phi_hat(u)^2 du + 2 s int_{u1+u2>=1} h h      (sigma <= 1)
  kappa_n = (-1)^n 2^(n-1) s int_{u1+..+un>=1} h(u1)..h(un)          (n >= 3)
with h(u) = sgn(u) phi_hat(u), s = +1 (SO even), s = -1 (USp, shifted SO odd).
Works over Fraction (exact) or float with the same code.
"""
from fractions import Fraction as F
from math import comb


# ---------- piecewise polynomials: list of (a, b, [c0, c1, ...]) in absolute x ----------
def padd(p, q):
    n = max(len(p), len(q)); z = p[0] * 0 if p else (q[0] * 0 if q else 0)
    return [(p[i] if i < len(p) else z) + (q[i] if i < len(q) else z) for i in range(n)]


def pmul(p, q):
    z = p[0] * 0
    r = [z] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def peval(p, x):
    s = p[0] * 0
    for c in reversed(p):
        s = s * x + c
    return s


def pcompose_lin(p, a, b):
    """p(a + b*t) as poly in t."""
    r = [p[0] * 0]; pw = [p[0] * 0 + 1]
    for c in p:
        r = padd(r, [c * x for x in pw]); pw = pmul(pw, [a, b])
    return r


def pint(p):
    z = p[0] * 0
    return [z] + [c / (k + 1) for k, c in enumerate(p)]


def conv_pieces(f, g, one):
    """Convolution of piecewise polys f, g -> list of pieces (unmerged)."""
    out = []
    for (a, b, p) in f:
        for (c, d, q) in g:
            # (f*g)(t) = int p(u) q(t-u) du, u in [max(a, t-d), min(b, t-c)]
            # bivariate integrand: sum_j q_j (t-u)^j p(u); expand in u with t-poly coeffs
            # represent as list over powers of u of t-polys
            terms = {}  # power of u -> t-poly
            for j, qj in enumerate(q):
                if qj == 0: continue
                for m in range(j + 1):  # (t-u)^j = sum C(j,m) t^(j-m) (-u)^m
                    coef = qj * comb(j, m) * (-1) ** m
                    tp = [one * 0] * (j - m) + [coef]
                    for i, pi in enumerate(p):
                        if pi == 0: continue
                        k = i + m
                        terms[k] = padd(terms.get(k, [one * 0]), [pi * x for x in tp])
            # antiderivative in u: u^(k+1)/(k+1) * T_k(t)
            def eval_at(lim_const, lim_slope):
                # u = lim_const + lim_slope * t
                tot = [one * 0]
                for k, tp in terms.items():
                    upow = [one]
                    for _ in range(k + 1):
                        upow = pmul(upow, [lim_const, lim_slope])
                    tot = padd(tot, [x / (k + 1) for x in pmul(upow, tp)])
                return tot
            bps = sorted({a + c, a + d, b + c, b + d})
            for lo, hi in zip(bps, bps[1:]):
                if hi <= lo: continue
                mid = (lo + hi) / 2
                # lower limit: a if a >= mid-d else t-d ; upper: b if b <= mid-c else t-c
                L = (a, one * 0) if a >= mid - d else (-d, one)
                U = (b, one * 0) if b <= mid - c else (-c, one)
                poly = padd(eval_at(*U), [-x for x in eval_at(*L)])
                out.append((lo, hi, poly))
    return merge(out, one)


def merge(pieces, one):
    bps = sorted({x for (a, b, _) in pieces for x in (a, b)})
    res = []
    for lo, hi in zip(bps, bps[1:]):
        acc = [one * 0]
        for (a, b, p) in pieces:
            if a <= lo and hi <= b:
                acc = padd(acc, p)
        res.append((lo, hi, acc))
    return res


def integral(pieces, lo=None, hi=None):
    s = None
    for (a, b, p) in pieces:
        A = a if lo is None else max(a, lo); B = b if hi is None else min(b, hi)
        if B <= A: continue
        P = pint(p); v = peval(P, B) - peval(P, A)
        s = v if s is None else s + v
    return s if s is not None else 0


def scale_pieces(pieces, c):
    return [(a, b, [c * x for x in p]) for (a, b, p) in pieces]


# ---------- test functions ----------
def g_poly(sigma, coeffs, one):
    """g(u) = sum_j b_j (2u/sigma)^(2j) on [-sigma/2, sigma/2] (even). Fejer: coeffs=[1]."""
    half = sigma / 2
    p = [one * 0] * (2 * len(coeffs) - 1)
    for j, b in enumerate(coeffs):
        p[2 * j] = b * (2 / sigma) ** (2 * j) if isinstance(sigma, float) else b * (F(2) / sigma) ** (2 * j)
    # split at 0 so phi_hat has a breakpoint at 0
    return [(-half, one * 0, p), (one * 0, half, p)]


def phi_hat_from_g(g, one):
    gt = [(-b, -a, pcompose_lin(p, one * 0, -one)) for (a, b, p) in g]  # g~(u) = g(-u)
    return conv_pieces(g, gt, one)


def cumulants(sigma, coeffs, nmax, s, one=F(1)):
    """Return [k1..knmax] for test function phi_hat = g*g~ normalised so phi(0)=1."""
    g = g_poly(sigma, coeffs, one)
    ph = phi_hat_from_g(g, one)
    phi0 = integral(ph)
    ph = scale_pieces(ph, one / phi0)
    h = [(a, b, p if a >= 0 else [-x for x in p]) for (a, b, p) in ph]
    ph0 = sum(peval(p, one * 0) for (a, b, p) in ph if a == 0) if any(a == 0 for (a, b, _) in ph) else None
    k = []
    k1 = ph0 + s * integral(ph, -one, one) / 2
    k.append(k1)
    if nmax >= 2:
        sq = [(a, b, pmul([abs_sign(a, one) * x for x in p], p)) for (a, b, p) in ph]
        base = 2 * integral([(a, b, pmul([one * 0, one], q)) for (a, b, q) in sq])
        hh = conv_pieces(h, h, one)
        k.append(base + 2 * s * integral(hh, one, None))
        hn = hh
        for n in range(3, nmax + 1):
            hn = conv_pieces(hn, h, one)
            k.append((-1) ** n * 2 ** (n - 1) * s * integral(hn, one, None))
    return k


def abs_sign(a, one):
    # |u| on a piece: u>=0 -> +u, u<0 -> -u ; we multiply p^2 by sign then by u
    return one if a >= 0 else -one


def raw_moments(k):
    """cumulants k1..kn -> raw moments m0..mn."""
    n = len(k); m = [k[0] * 0 + 1]
    for j in range(1, n + 1):
        m.append(sum(comb(j - 1, i - 1) * k[i - 1] * m[j - i] for i in range(1, j + 1)))
    return m


if __name__ == "__main__":
    for s in (1, -1):
        print("s=", s)
        print(" sigma=1/2:", [str(x) for x in cumulants(F(1, 2), [F(1)], 4, s)])
        print(" sigma=2/3:", [str(x) for x in cumulants(F(2, 3), [F(1)], 3, s)])
        print(" sigma=1/3:", [str(x) for x in cumulants(F(1, 3), [F(1)], 6, s)])
    # Cohen et al. Appendix D: SO(odd) P(m0>=5) <= (2/5)^4 * 31/105 from 4th central moment at 1/2
    k = cumulants(F(1, 2), [F(1)], 4, -1)
    c4 = k[3] + 3 * k[1] ** 2
    print("central 4th (USp/shifted SO odd) at 1/2 =", c4, " -> (2/5)^4*c4 =", float(F(2, 5) ** 4 * c4))


# ---------- fast grid engine for searching (exact engine certifies the winner) ----------
def cumulants_grid(sigma, coeffs, nmax, s, M=1500):
    """Same cumulants, sign-term integrals by FFT convolution on a cell grid.
    Error is O(1/M); used only to steer the test-function search."""
    import numpy as np
    from scipy.signal import fftconvolve
    one = F(1)
    cf = [F(float(c)) for c in coeffs]
    g = g_poly(F(sigma), cf, one)
    ph = phi_hat_from_g(g, one)
    phi0 = integral(ph)
    ph = scale_pieces(ph, one / phi0)
    sig = float(sigma)
    d = sig / M
    u = -sig + d * (np.arange(2 * M) + 0.5)
    vals = np.zeros_like(u)
    for (a, b, p) in ph:
        pf = [float(c) for c in p]
        msk = (u >= float(a)) & (u < float(b))
        vals[msk] = np.polyval(pf[::-1], u[msk])
    h = np.sign(u) * vals
    ph0 = float(sum(peval(p, 0) for (a, b, p) in ph if a == 0))
    k = [ph0 + s * float(integral(ph, -one, one)) / 2]
    if nmax >= 2:
        sq = [(a, b, pmul(p, p)) for (a, b, p) in ph]
        base = 2 * float(integral([(a, b, pmul([0, (1 if a >= 0 else -1)], q)) for (a, b, q) in sq]))
        hn = h.copy(); start = u[0]
        for n in range(2, nmax + 1):
            hn = fftconvolve(hn, h) * d
            start = start + u[0]
            t = start + d * np.arange(len(hn))
            # cell-centred samples; integrate over t >= 1 with fractional first cell
            w = np.clip((t + d / 2 - 1.0) / d, 0.0, 1.0)
            I = float((hn * w).sum() * d)
            term = (-1) ** n * 2 ** (n - 1) * s * I
            k.append(base + term if n == 2 else term)
    return k
