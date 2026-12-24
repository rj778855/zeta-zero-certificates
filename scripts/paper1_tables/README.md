# Paper 1 certified tables: generator

Recomputes every row of `ZetaZeroCertificates/Paper1Tables.lean` (Theorem 4.2 of `paper/lukacs_katz_sarnak.tex`).

- `cumulants.py` exact Katz-Sarnak cumulants (signed-simplex formula, exact piecewise-polynomial convolution in rationals); `python cumulants.py` reproduces every cumulant in Proposition 3.1 and Cohen et al. App. D (0.00756).
- `bounds.py` best product-of-squares certificate and the moment linear-program check.
- `rmt_check.py` independent Monte Carlo check on Haar SO(2N), SO(2N+1).
- `pipeline.py` runs everything (Fejer bounds, Monte Carlo, test-function search, exact certificates, Lean file); resumable.
- `lean_emit.py`, `mklib.py` write the Lean module.
- `table.json` exact cumulants, moments, roots and test functions for every row; `rmt_check_results.json` the Monte Carlo output.

Needs Python 3 with numpy and scipy.
