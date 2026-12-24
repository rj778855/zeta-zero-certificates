"""Paper 1 autonomous pipeline: certified vanishing-order tables.

Stages (resumable, state in results/):
  1 fejer   - Fejer test function, every safe (moment order n, support) pair, exact bounds
  2 rmt     - independent random-matrix Monte Carlo check of the cumulant formula
  3 search  - optimise the test function shape g (phi_hat = g * g~) per (family, r, n)
  4 table   - best certified bound per (family, r) + exact rational certificate
  5 lean    - emit Lean certificate file and build it
Progress is written to status.json.
"""
import json, os, sys, time, subprocess, traceback
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
from cumulants import cumulants, raw_moments, cumulants_grid
from bounds import best_product, exact_certificate, lp_floor, ceil_sig

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results"); os.makedirs(RES, exist_ok=True)
STATUS = os.path.join(HERE, "status.json")
NMAX = 8
SHRINK = F(9999, 10000)  # support strictly inside the open interval

# Published comparators (literature check 2026-12-23)
PRIOR = {
    ("SO+", 4): (0.04731, "Boldyriew-Chen-Devlin-Miller-Zhao (2-level, reconstructed from Table 1)"),
    ("SO+", 6): (0.0023465, "Dutta-Miller 2024 n=6 (printed 0.0033465; their formula gives 0.0023465)"),
    ("SO+", 8): (0.00057921, "Dutta-Miller 2024"),
    ("SO+", 10): (1.1438e-6, "Dutta-Miller 2024"),
    ("SO-", 3): (0.111111, "Dutta-Miller 2024"),
    ("SO-", 5): (0.0075581, "Cohen et al. 2026 App. D (4th moment, support 1/2)"),
    ("SO-", 7): (0.00029279, "Dutta-Miller 2024"),
    ("SO-", 9): (7.656e-6, "Dutta-Miller 2024"),
}
FAMILIES = {
    # name: (s, rows r, threshold shift, support rule)
    "SO+": (1, [2, 4, 6, 8, 10], 0, "split"),
    "SO-": (-1, [3, 5, 7, 9], 1, "split"),   # shifted statistic X-1 >= m0-1
    "USp": (-1, [2, 4, 6, 8, 10], 0, "usp"),
}


def support(n, rule):
    """Largest safe support for moments up to order n."""
    if n == 1:
        return F(2)
    if rule == "usp":
        return F(2, n)                       # Gao + ERGR: sum |u_i| < 2
    return F(2, n) if n % 2 == 0 else F(2, n + 1)  # Cohen et al. Thm 1.2, integer a


def status(stage, msg, extra=None):
    st = {"updated": time.strftime("%Y-%m-%d %H:%M:%S %Z"), "stage": stage, "message": msg}
    if os.path.exists(STATUS):
        try:
            old = json.load(open(STATUS)); old.update(st); st = old
        except Exception:
            pass
    if extra:
        st.update(extra)
    json.dump(st, open(STATUS + ".tmp", "w"), indent=1); os.replace(STATUS + ".tmp", STATUS)


def save(name, obj):
    json.dump(obj, open(os.path.join(RES, name + ".tmp"), "w"), indent=1)
    os.replace(os.path.join(RES, name + ".tmp"), os.path.join(RES, name))


def load(name):
    p = os.path.join(RES, name)
    return json.load(open(p)) if os.path.exists(p) else None


def certify(fam, r, n, coeffs_frac, sigma):
    s, _, shift, rule = FAMILIES[fam]
    k = cumulants(sigma, coeffs_frac, n, s)
    m = raw_moments(k)
    thr = r - shift
    v, e, roots = best_product(m, thr)
    ex, rr = exact_certificate(m, thr, e, roots)
    return {"family": fam, "r": r, "n": n, "sigma": str(sigma), "g": [str(c) for c in coeffs_frac],
            "cumulants": [str(x) for x in k], "moments": [str(x) for x in m],
            "threshold": thr, "e": e, "roots": [str(a) for a in rr],
            "bound_exact": str(ex), "bound": float(ex), "claim": str(ceil_sig(ex)),
            "lp_floor": lp_floor(m, thr)}


# ---------------- stage 1 ----------------
def stage_fejer():
    out = load("fejer.json") or {}
    jobs = [(fam, r, n) for fam in FAMILIES for r in FAMILIES[fam][1] for n in range(1, NMAX + 1)]
    for i, (fam, r, n) in enumerate(jobs):
        key = "%s|%d|%d" % (fam, r, n)
        if key in out:
            continue
        status("1 fejer", "Fejer %s r=%d n=%d (%d/%d)" % (fam, r, n, i + 1, len(jobs)))
        sig = support(n, FAMILIES[fam][3]) * SHRINK
        try:
            out[key] = certify(fam, r, n, [F(1)], sig)
        except Exception as ex:
            out[key] = {"error": repr(ex)}
        save("fejer.json", out)
    return out


# ---------------- stage 2 ----------------
def stage_rmt():
    if load("rmt.json"):
        return
    import rmt_check
    res = {}
    for sig in (0.3, 0.45):
        status("2 rmt", "random-matrix check at support %.2f (100k matrices x 2 groups)" % sig)
        res[str(sig)] = rmt_check.run(N=100, sigma=sig, nsamp=100000)
    save("rmt.json", res)


# ---------------- stage 3 ----------------
def float_bound(fam, r, n, b, sigma):
    s, _, shift, _ = FAMILIES[fam]
    coeffs = [1.0] + list(b)
    try:
        k = cumulants_grid(sigma, coeffs, n, s)
        m = raw_moments(k)
        if not all(np.isfinite(x) for x in m):
            return 1e9
        v, _, _ = best_product(m, r - shift, starts=4)
        return v if np.isfinite(v) and v > 0 else 1e9
    except Exception:
        return 1e9


def stage_search(fejer):
    out = load("search.json") or {}
    # only the (family, r, n) combinations that were the top-2 Fejer choices per (family, r)
    picks = []
    for fam in FAMILIES:
        for r in FAMILIES[fam][1]:
            rows = sorted([(v["bound"], int(k.split("|")[2])) for k, v in fejer.items()
                           if k.startswith("%s|%d|" % (fam, r)) and "bound" in v])
            picks += [(fam, r, n) for _, n in rows[:2]]
    for i, (fam, r, n) in enumerate(picks):
        key = "%s|%d|%d" % (fam, r, n)
        if key in out and out[key].get("done"):
            continue
        sig = support(n, FAMILIES[fam][3]) * SHRINK
        base = fejer[key]["bound"]
        best = out.get(key, {"bound": base, "b": [0.0, 0.0, 0.0]})
        rng = np.random.default_rng(hash(key) % 2 ** 32)
        for rep in range(6):
            status("3 search", "test-function search %s r=%d n=%d restart %d/6 (%d/%d); Fejer %.4g, best %.4g"
                   % (fam, r, n, rep + 1, i + 1, len(picks), base, best["bound"]))
            x0 = np.array(best["b"]) + rng.normal(0, 0.3 if rep else 0.05, 3)
            res = minimize(lambda b: float_bound(fam, r, n, b, sig), x0, method="Nelder-Mead",
                           options={"maxiter": 250, "xatol": 1e-5, "fatol": 1e-9})
            if res.fun < best["bound"]:
                best = {"bound": float(res.fun), "b": [float(x) for x in res.x]}
            out[key] = dict(best, fejer=base, done=False)
            save("search.json", out)
        out[key]["done"] = True
        save("search.json", out)
    return out


# ---------------- stage 4 ----------------
def stage_table(fejer, search):
    table = load("table.json") or {}
    for fam in FAMILIES:
        for r in FAMILIES[fam][1]:
            tkey = "%s|%d" % (fam, r)
            if tkey in table:
                continue
            status("4 table", "exact certificate %s r=%d" % (fam, r))
            cands = [v for k, v in fejer.items() if k.startswith(tkey + "|") and "bound" in v]
            best = min(cands, key=lambda v: v["bound"])
            fej_best = best
            for k, v in search.items():
                if k.startswith(tkey + "|") and v["bound"] < best["bound"] * (1 - 1e-4):
                    n = int(k.split("|")[2])
                    sig = support(n, FAMILIES[fam][3]) * SHRINK
                    g = [F(1)] + [F(x).limit_denominator(10 ** 4) for x in v["b"]]
                    try:
                        c = certify(fam, r, n, g, sig)
                        if c["bound"] < best["bound"]:
                            best = c
                    except Exception as ex:
                        print("exact recompute failed", k, ex, flush=True)
            prior = PRIOR.get((fam, r))
            table[tkey] = {"best": best, "fejer_best": fej_best,
                           "prior": prior[0] if prior else None, "prior_source": prior[1] if prior else None}
            save("table.json", table)
    return table


# ---------------- stage 5 ----------------
def stage_lean(table):
    import lean_emit
    status("5 lean", "writing and building Lean certificates")
    path = lean_emit.write(table, os.path.join(HERE, "Paper1Tables.lean"))
    proj = os.path.expanduser("~/zeta-zero-certificates")
    t = time.time()
    p = subprocess.run(["bash", "-c", "export PATH=$HOME/.elan/bin:$PATH && cd %s && timeout 3000 lake env lean %s" % (proj, path)],
                       capture_output=True, text=True)
    ok = p.returncode == 0 and "error" not in p.stdout.lower() and "sorryAx" not in p.stdout
    save("lean.json", {"ok": ok, "seconds": time.time() - t, "stdout": p.stdout[-6000:], "stderr": p.stderr[-3000:]})
    return ok


def summary(table, lean_ok):
    rows = []
    for k, v in table.items():
        b = v["best"]
        rows.append({"family": v["best"]["family"], "r": b["r"], "bound": b["bound"], "claim": b["claim"],
                     "n": b["n"], "sigma": b["sigma"], "fejer": v["fejer_best"]["bound"],
                     "lp_floor": b["lp_floor"], "prior": v["prior"], "prior_source": v["prior_source"],
                     "shape": "Fejer" if b["g"] == ["1"] else "optimised"})
    return {"rows": rows, "lean_ok": lean_ok}


def main():
    try:
        status("start", "pipeline started", {"started": time.strftime("%Y-%m-%d %H:%M %Z"), "done": False})
        fejer = stage_fejer()
        stage_rmt()
        search = stage_search(fejer)
        table = stage_table(fejer, search)
        lean_ok = stage_lean(table)
        status("done", "finished: certified table ready" + ("" if lean_ok else " (Lean build FAILED - see results/lean.json)"),
               {"done": True, "summary": summary(table, lean_ok),
                "rmt": load("rmt.json")})
    except Exception:
        status("error", traceback.format_exc()[-1500:])
        raise


if __name__ == "__main__":
    main()
