#!/usr/bin/env python3
"""
exact_cert_check.py — Exact symbolic rational evaluator and adversarial
verifier for Conrey (1989) 1-piece mollifier candidates at theta = 4/7.

For any rational polynomials P(u), Q(y) and rational R, computes the EXACT
rational pair (A0, B0) in Q x Q such that:
    c(P, Q, R, 4/7) = A0 + B0 * exp(2*R)
using exact Fraction arithmetic (zero quadrature error).
Also cross-checks against direct 2D Gauss-Legendre quadrature and verifies
all boundary conditions identically in Q[x].
"""

from fractions import Fraction
from decimal import Decimal, getcontext
import math

getcontext().prec = 60


def poly_mul(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add(p, q):
    n = max(len(p), len(q))
    res = [Fraction(0)] * n
    for i in range(len(p)):
        res[i] += p[i]
    for i in range(len(q)):
        res[i] += q[i]
    return res


def poly_scale(p, s):
    return [a * s for a in p]


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[k] * k for k in range(1, len(p))]


def poly_eval(p, x):
    s = Fraction(0)
    for a in reversed(p):
        s = s * x + a
    return s


def poly_int_01(p):
    """Exact integral of polynomial p(u) over [0, 1]."""
    return sum(a / (k + 1) for k, a in enumerate(p))


def poly_compose_1_minus_2y(a0, b_odd):
    """Build Q(y) = a0 + sum_{k>=0} b_odd[k] * (1 - 2y)^{2k+1} in monomial basis."""
    Q = [a0]
    u = [Fraction(1), Fraction(-2)]  # 1 - 2y
    u2 = poly_mul(u, u)
    upow = u  # (1 - 2y)^1
    for bk in b_odd:
        Q = poly_add(Q, poly_scale(upow, bk))
        upow = poly_mul(upow, u2)
    return Q


def poly_eval_1_minus_y(Q):
    """Compute Q(1 - y) in monomial basis."""
    res = [Fraction(0)]
    one_minus_y = [Fraction(1), Fraction(-1)]
    p = [Fraction(1)]
    for coeff in Q:
        res = poly_add(res, poly_scale(p, coeff))
        p = poly_mul(p, one_minus_y)
    return res


def exact_exp_moment(k, twoR):
    """
    Exact integral E_k = int_0^1 y^k * exp(twoR * y) dy = A + B * exp(twoR)
    with A, B in Q.
    Recurrence: E_0 = (-1/twoR) + (1/twoR)*exp(twoR)
                E_k = (1/twoR)*exp(twoR) - (k/twoR)*E_{k-1}
    """
    A = Fraction(-1) / twoR
    B = Fraction(1) / twoR
    for j in range(1, k + 1):
        A = -(Fraction(j) / twoR) * A
        B = (Fraction(1) / twoR) - (Fraction(j) / twoR) * B
    return A, B


def exact_poly_exp_int(poly, twoR):
    """Exact int_0^1 poly(y) * exp(twoR * y) dy = A + B * exp(twoR)."""
    A_tot = Fraction(0)
    B_tot = Fraction(0)
    for k, coeff in enumerate(poly):
        if coeff != 0:
            Ak, Bk = exact_exp_moment(k, twoR)
            A_tot += coeff * Ak
            B_tot += coeff * Bk
    return A_tot, B_tot


def exact_c_formula(P, Q, R, theta=Fraction(4, 7)):
    """
    Exact c(P, Q, R, theta) = A0 + B0 * exp(2R), with A0, B0 in Q.
    Also verifies boundary conditions P(0)=0, P(1)=1, Q(0)=1, and Q(y)+Q(1-y)=const.
    """
    # Boundary checks
    assert poly_eval(P, Fraction(0)) == 0, "P(0) != 0"
    assert poly_eval(P, Fraction(1)) == 1, "P(1) != 1"
    assert poly_eval(Q, Fraction(0)) == 1, "Q(0) != 1"

    Q_sym = poly_add(Q, poly_eval_1_minus_y(Q))
    const_sum = Q_sym[0]
    for k in range(1, len(Q_sym)):
        assert Q_sym[k] == 0, f"Q(y)+Q(1-y) not constant at degree {k}: {Q_sym[k]}"
    assert const_sum > 0, "Q(y)+Q(1-y) <= 0"

    dP = poly_deriv(P)
    I_pp = poly_int_01(poly_mul(P, P))
    I_dpdp = poly_int_01(poly_mul(dP, dP))
    I_pdp = poly_int_01(poly_mul(P, dP))
    assert I_pdp == Fraction(1, 2), "int P*P' != 1/2"

    dQ = poly_deriv(Q)
    gQ = poly_add(dQ, poly_scale(Q, R))  # Q'(y) + R*Q(y)

    twoR = 2 * R
    A00, B00 = exact_poly_exp_int(poly_mul(Q, Q), twoR)
    A11, B11 = exact_poly_exp_int(poly_mul(gQ, gQ), twoR)
    A01, B01 = exact_poly_exp_int(poly_mul(Q, gQ), twoR)

    # Verify cross-term identity: J01 = (Q(1)^2 * exp(2R) - 1) / 2
    q1 = poly_eval(Q, Fraction(1))
    assert A01 == Fraction(-1, 2), f"A01 mismatch: {A01}"
    assert B01 == (q1 * q1) / 2, f"B01 mismatch: {B01}"

    # Direct full expansion: 1 + (1/theta)*I_dpdp*J00 + 2*I_pdp*J01 + theta*I_pp*J11
    A0 = Fraction(1) + (I_dpdp / theta) * A00 + 2 * I_pdp * A01 + (theta * I_pp) * A11
    B0 = (I_dpdp / theta) * B00 + 2 * I_pdp * B01 + (theta * I_pp) * B11

    return A0, B0, const_sum, I_pp, I_dpdp


def eval_2d_float(P, Q, R, theta=4.0 / 7.0, N=64):
    """Independent floating-point 2D midpoint/GL cross-check."""
    Pf = [float(c) for c in P]
    dPf = [float(c) for c in poly_deriv(P)]
    Qf = [float(c) for c in Q]
    dQf = [float(c) for c in poly_deriv(Q)]
    Rf = float(R)

    def peval(cs, x):
        s = 0.0
        for a in reversed(cs):
            s = s * x + a
        return s

    # Build N-point Gauss-Legendre on [0, 1]
    xs = [0.0] * N
    ws = [0.0] * N
    m = (N + 1) // 2
    for i in range(m):
        z = math.cos(math.pi * (i + 0.75) / (N + 0.5))
        for _ in range(50):
            p1, p2 = 1.0, 0.0
            for j in range(1, N + 1):
                p3, p2 = p2, p1
                p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j
            pp = N * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-16:
                break
        xs[i] = 0.5 * (1.0 - z)
        xs[N - 1 - i] = 0.5 * (1.0 + z)
        wi = 1.0 / ((1.0 - z * z) * pp * pp)
        ws[i] = ws[N - 1 - i] = wi

    tot = 0.0
    for iy in range(N):
        y, wy = xs[iy], ws[iy]
        ey = math.exp(2.0 * Rf * y)
        qy = peval(Qf, y)
        gy = peval(dQf, y) + Rf * qy
        inner = 0.0
        for iu in range(N):
            u, wu = xs[iu], ws[iu]
            val = peval(dPf, u) * qy + theta * peval(Pf, u) * gy
            inner += wu * val * val
        tot += wy * ey * inner
    return 1.0 + tot / theta


def taylor_exp_bounds(x_frac, n_terms=28):
    """
    Rigorous rational lower and upper bounds on exp(x) for x > 0:
      sum_{k=0}^{n} x^k/k!  <  exp(x)  <  sum_{k=0}^{n} x^k/k! + x^{n+1}/((n+1)! * (1 - x/(n+2)))
    """
    s = Fraction(0)
    term = Fraction(1)
    for k in range(n_terms + 1):
        s += term
        term = term * x_frac / (k + 1)
    # Now term = x^{n+1} / (n+1)!
    rem_upper = term / (1 - x_frac / (n_terms + 2))
    return s, s + rem_upper


def check_candidate(name, P, a0, b_odd, R):
    Q = poly_compose_1_minus_2y(a0, b_odd)
    A0, B0, const_sum, I_pp, I_dpdp = exact_c_formula(P, Q, R)

    # 60-digit Decimal evaluation
    twoR_dec = Decimal(2 * R.numerator) / Decimal(R.denominator)
    e2R_dec = twoR_dec.exp()
    A0_dec = Decimal(A0.numerator) / Decimal(A0.denominator)
    B0_dec = Decimal(B0.numerator) / Decimal(B0.denominator)
    c_exact = A0_dec + B0_dec * e2R_dec
    R_dec = Decimal(R.numerator) / Decimal(R.denominator)
    kap_exact = Decimal(1) - c_exact.ln() / R_dec

    # Rigorous rational upper bound on c via Taylor series for exp(2R)
    e_lo, e_hi = taylor_exp_bounds(2 * R, n_terms=28)
    c_rat_upper = A0 + (B0 * e_hi if B0 >= 0 else B0 * e_lo)
    c_rat_upper_dec = Decimal(c_rat_upper.numerator) / Decimal(c_rat_upper.denominator)
    kap_cert_lower = Decimal(1) - c_rat_upper_dec.ln() / R_dec

    # Independent 2D GL64 float check
    c_2d = eval_2d_float(P, Q, R, N=64)
    diff_2d = abs(float(c_exact) - c_2d)

    print(f"=== {name} ===")
    print(f"  R = {R} ({float(R):.6f}), theta = 4/7")
    print(f"  P(u) = " + " + ".join(f"({c})*u^{k}" for k, c in enumerate(P) if c != 0))
    print(f"  Q(y) = {a0} + " + " + ".join(f"({b})*(1-2y)^{2*k+1}" for k, b in enumerate(b_odd)))
    print(f"  Boundary checks (exact Q): P(0)=0, P(1)=1, Q(0)=1, Q(y)+Q(1-y)={const_sum} [PASS]")
    print(f"  I_pp   = {I_pp}")
    print(f"  I_dpdp = {I_dpdp}")
    print(f"  Exact algebraic c = A0 + B0*exp(2R):")
    print(f"    A0 = {A0}  (~ {float(A0):.12f})")
    print(f"    B0 = {B0}  (~ {float(B0):.12f})")
    print(f"  c (60-digit exact)  = {c_exact:.20f}")
    print(f"  c (2D GL64 float)   = {c_2d:.15f}  (|diff| = {diff_2d:.3e})")
    print(f"  c_rat_upper (28-t)  = {c_rat_upper_dec:.20f}")
    print(f"  kappa (exact)       = {kap_exact:.15f}")
    print(f"  kappa (certified >=)= {kap_cert_lower:.15f}\n")


if __name__ == "__main__":
    # Candidate A: Strict Q(y)+Q(1-y)=1, odd degree-5 P, degree-5 Q
    # From optimizer: R ~ 1.326, P(u) ~ 0.862*u + 0.132*u^3 + 0.006*u^5
    # Q(y) = 1/2 + 0.624*(1-2y) - 0.169*(1-2y)^3 + 0.045*(1-2y)^5
    P_A = [Fraction(0), Fraction(862, 1000), Fraction(0), Fraction(132, 1000), Fraction(0), Fraction(6, 1000)]
    check_candidate(
        "Candidate A (Strict Q(x)+Q(1-x)=1, deg(P)=5 odd, deg(Q)=5)",
        P_A,
        Fraction(1, 2),
        [Fraction(624, 1000), Fraction(-169, 1000), Fraction(45, 1000)],
        Fraction(1326, 1000),
    )

    # Candidate B: Conrey Q(x)+Q(1-x)=2*a0>0, odd degree-5 P, degree-5 Q
    # From optimizer: R ~ 1.291, a0 ~ 0.4927, b ~ [0.6198, -0.1543, 0.0418]
    # P(u) ~ 0.850*u + 0.143*u^3 + 0.007*u^5
    P_B = [Fraction(0), Fraction(850, 1000), Fraction(0), Fraction(143, 1000), Fraction(0), Fraction(7, 1000)]
    check_candidate(
        "Candidate B (Conrey Q(x)+Q(1-x)=2*a0>0, deg(P)=5 odd, deg(Q)=5)",
        P_B,
        Fraction(4927, 10000),
        [Fraction(6198, 10000), Fraction(-1543, 10000), Fraction(418, 10000)],
        Fraction(1291, 1000),
    )

    # Candidate C: Simple critical-line zeros (kappa*), linear Q, odd degree-5 P
    # From optimizer: R ~ 1.132, a0 ~ 0.486, b0 = 0.514, P(u) ~ 0.837*u + 0.154*u^3 + 0.009*u^5
    P_C = [Fraction(0), Fraction(837, 1000), Fraction(0), Fraction(154, 1000), Fraction(0), Fraction(9, 1000)]
    check_candidate(
        "Candidate C (Simple Zeros kappa*, linear Q, deg(P)=5 odd)",
        P_C,
        Fraction(486, 1000),
        [Fraction(514, 1000)],
        Fraction(1132, 1000),
    )
