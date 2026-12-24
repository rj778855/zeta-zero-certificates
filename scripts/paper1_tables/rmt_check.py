"""Independent Monte Carlo check of the exact cumulant formula.

Samples Haar SO(2N) (s=+1) and SO(2N+1) with the forced eigenvalue 1 removed (s=-1),
computes X = sum_j phi(x_j) with x_j = theta_j * size / (2 pi), phi = Fejer(sigma),
and compares sample cumulants k1..k4 (bootstrap standard errors) with the exact values.
Finite-N corrections are O(1/N).
"""
import json, sys, time
import numpy as np
from multiprocessing import Pool
from fractions import Fraction as F


def haar_orth(n, rng):
    z = rng.standard_normal((n, n))
    q, r = np.linalg.qr(z)
    q = q * np.sign(np.diag(r))
    if np.linalg.det(q) < 0:
        q[:, 0] = -q[:, 0]
    return q


def fejer(x, sigma):
    y = np.pi * sigma * x
    out = np.ones_like(y)
    nz = np.abs(y) > 1e-12
    out[nz] = (np.sin(y[nz]) / y[nz]) ** 2
    return out


def worker(args):
    size, odd, sigma, nsamp, seed = args
    rng = np.random.default_rng(seed)
    xs = np.empty(nsamp)
    for i in range(nsamp):
        q = haar_orth(size, rng)
        th = np.angle(np.linalg.eigvals(q))
        if odd:  # drop the forced eigenvalue closest to angle 0
            th = np.delete(th, np.argmin(np.abs(th)))
        xs[i] = fejer(th * size / (2 * np.pi), sigma).sum()
    return xs


def cum(x):
    m = x.mean(); c = x - m
    k2 = (c ** 2).mean(); k3 = (c ** 3).mean(); k4 = (c ** 4).mean() - 3 * k2 ** 2
    return np.array([m, k2, k3, k4])


def run(N=100, sigma=0.45, nsamp=100000, procs=4):
    from cumulants import cumulants
    out = {}
    for odd in (False, True):
        size = 2 * N + (1 if odd else 0)
        chunks = [(size, odd, sigma, nsamp // procs, 1000 * odd + i) for i in range(procs)]
        with Pool(procs) as p:
            x = np.concatenate(p.map(worker, chunks))
        est = cum(x)
        rng = np.random.default_rng(7)
        boots = np.array([cum(x[rng.integers(0, len(x), len(x))]) for _ in range(200)])
        se = boots.std(axis=0)
        s = -1 if odd else 1
        ex = [float(v) for v in cumulants(F(sigma).limit_denominator(10 ** 6), [F(1)], 4, s)]
        z = [(est[i] - ex[i]) / se[i] for i in range(4)]
        out["SO(odd) shifted" if odd else "SO(even)"] = {
            "exact": ex, "monte_carlo": est.tolist(), "se": se.tolist(), "z": z}
    return out


if __name__ == "__main__":
    t = time.time()
    sig = float(sys.argv[1]) if len(sys.argv) > 1 else 0.45
    ns = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    res = run(sigma=sig, nsamp=ns)
    res["seconds"] = time.time() - t
    print(json.dumps(res, indent=1))
