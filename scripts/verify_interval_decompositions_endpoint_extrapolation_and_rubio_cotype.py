"""Floating-point checks of formulas used in the paper.  None of them is part of a proof.

Usage: python3 scripts/verify_interval_decompositions_endpoint_extrapolation_and_rubio_cotype.py
Writes scripts/interval_decompositions_endpoint_extrapolation_and_rubio_cotype_verification.json and exits with status 1 if a
check fails.
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

rng = np.random.default_rng(20261222)
M = 1 << 12
T = np.arange(M) / M
out = {}


def record(name, ok, **data):
    out[name] = {"ok": bool(ok), **{k: float(v) if isinstance(v, (float, np.floating)) else v for k, v in data.items()}}


def lp(f, p):
    return float(np.mean(np.abs(f) ** p) ** (1 / p))


def lq(u, q):
    u = np.asarray(u)
    return float(u.max()) if q == np.inf else float(np.sum(u ** q) ** (1 / q))


# 1. exponents: symmetry of theta under conjugation, s = q r'/p' (r <= p), s = q r/p (r >= p), duality
conj = lambda x: x / (x - 1)
theta = lambda p, r: min(p / r, conj(p) / conj(r))
bad = 0
grid = [Q(k, 7) for k in range(8, 50, 3)]
for p in grid:
    for r in grid:
        th = theta(p, r)
        bad += th != theta(conj(p), conj(r)) or not 0 < th <= 1
        bad += th != (p / r if r >= p else conj(p) / conj(r))
        for q in grid:
            s1 = conj(q) / th            # s'
            s = conj(s1)
            bad += 1 - 1 / s != th * (1 - 1 / q) or not 1 < s <= q
            if q >= p:                   # exponent used for r < p: q/p * r * (p-1)/(r-1)
                e = q / p * (r * (p - 1) / (r - 1) if r < p else r)
                bad += e != q / th or e < q
record("exponents", bad == 0, violations=int(bad), cases=len(grid) ** 3)

# 2. the end multipliers 1 - (n + 1/2)/l and their kernels, for all lengths including 1, 2 and odd ones
worst, pou = 0.0, 0.0
tri = lambda l, n: max(0.0, 1 - abs(n) / l)
for l in list(range(1, 34)) + [64, 101, 255]:
    chi = lambda n: 0.5 * (tri(l, n) + tri(l, n + 1))
    k = sum(chi(n) * np.exp(2j * np.pi * n * T) for n in range(-l - 1, l + 1))
    worst = max(worst, lp(k, 1))
    pou = max(pou, max(abs(chi(n) + chi(l - 1 - n) - 1) for n in range(l)),
              max(abs(chi(n) - (1 - (n + 0.5) / l)) for n in range(l)))
record("end_kernels", worst <= 1 + 1e-9 and pou < 1e-12, max_L1_norm=worst, partition_of_unity_error=pou)

# 3. translates of the Fejer kernel: sum N; lower bound N/4 on (0, 1/(6N)]; growth N^(1/q - 1/p)
fej = lambda N, t: np.abs(sum(np.exp(2j * np.pi * k * t) for k in range(N))) ** 2 / N
err, low = 0.0, np.inf
for N in [1, 2, 3, 5, 8, 13]:
    err = max(err, float(np.max(np.abs(sum(fej(N, T - j / N) for j in range(N)) - N))))
    low = min(low, float(np.min(fej(N, np.linspace(1e-6, 1 / (6 * N), 200))) / N))
record("fejer_translates", err < 1e-9 and low >= 0.25, sum_error=err, min_ratio_to_N=low)
p, q = 3.0, 2.0
ratios = []
for N in [2, 4, 8, 16]:
    t = np.arange(1 << 15) / (1 << 15)
    f = sum(np.exp(2j * np.pi * 2 * N * j * t) * fej(N, t - j / N) for j in range(N))
    ratios.append(N ** (1 / q) * lp(fej(N, t), p) / lp(f, p))
slope = np.polyfit(np.log([2, 4, 8, 16]), np.log(ratios), 1)[0]
record("q_below_p_fails", ratios == sorted(ratios) and abs(slope - (1 / q - 1 / p)) < 0.1, slope=float(slope),
       expected=1 / q - 1 / p, ratios=[round(x, 4) for x in ratios])

# 4. layer-cake identities for truncations
f = np.abs(rng.standard_normal(4000)) ** 1.5
S = np.exp(np.linspace(np.log(1e-7), np.log(f.max() * 1e5), 400001))
order = np.sort(f)
rel = []
for p, r in [(3.0, 1.7), (1.5, 2.6)]:
    cs = np.concatenate([[0], np.cumsum(order ** p)]) / len(f)
    idx = np.searchsorted(order, S, side="right")
    inner = cs[idx] if r < p else cs[-1] - cs[idx]
    val = np.trapezoid(S ** (r - p) * inner, np.log(S))
    rel.append(abs(val * abs(p - r) / np.mean(f ** r) - 1))
record("truncation_integrals", max(rel) < 2e-2, relative_errors=[float(x) for x in rel])

# 5. extremal families for X = C, p = q = 2, where theta(2, r) = 2/max(r, r').  Lower estimates hold with
#    s = max(r, r') and upper estimates with s = min(r, r').  Family "dirichlet": the Dirichlet kernel of
#    length N, cut into blocks of equal length m.  Family "fejer": the sum of the translates K_N(t - j/N)
#    of the Fejer kernel, moved to disjoint frequency intervals; one part for each translate.  At the exponent
#    of the theorems the quotients have to stay bounded and must not decay (the family is extremal).
#    Negative controls: with an exponent beyond the endpoint the same test has to reject the quotients, and
#    they have to grow with the predicted power of N.
def norm_from_coefficients(c, r, grid):
    return lp(np.fft.ifft(c, grid) * grid, r)


def dirichlet(N, m, r):
    grid = 8 * N
    whole = norm_from_coefficients(np.ones(N), r, grid)
    return whole, norm_from_coefficients(np.ones(m), r, grid), N // m


def fejer_sum(N, r):
    k = np.arange(-N + 1, N)
    c = np.zeros(2 * N * N, dtype=complex)
    for j in range(N):
        c[2 * N * j + N - 1 + k] = (1 - np.abs(k) / N) * np.exp(-2j * np.pi * j * k / N)
    grid = 1 << int(np.ceil(np.log2(16 * N * N)))
    return norm_from_coefficients(c, r, grid), norm_from_coefficients(1 - np.abs(k) / N, r, grid), N


def quotients(data, s, kind):
    # all parts of a family have the same norm, so the l^s norm is part * number^(1/s)
    lower = np.array([part * number ** (1 / s) / whole for whole, part, number in data])
    return lower if kind == "lower" else 1 / lower


def bounded(ratios, sizes):
    slope = float(np.polyfit(np.log(sizes[-4:]), np.log(ratios[-4:]), 1)[0])
    return max(ratios) <= 2 and abs(slope) <= 0.03, slope


families = {}
extremal_ok = True
for family, kind, rs in [("dirichlet", "lower", [1.4, 1.6, 1.8]), ("fejer", "lower", [2.5, 4.0, 6.0]),
                         ("dirichlet", "upper", [2.5, 4.0, 6.0]), ("fejer", "upper", [1.4, 1.6, 1.8])]:
    sizes = [2 ** k for k in (range(7, 15) if family == "dirichlet" else range(2, 8))]
    for r in rs:
        s = max(r, conj(r)) if kind == "lower" else min(r, conj(r))
        blocks = [1, 8] if family == "dirichlet" else [None]
        for m in blocks:
            data = [dirichlet(N, m, r) if family == "dirichlet" else fejer_sum(N, r) for N in sizes]
            good, slope = bounded(quotients(data, s, kind), sizes)
            entry = {"r": r, "s": s, "max_ratio": float(max(quotients(data, s, kind))),
                     "ratio_at_largest_N": float(quotients(data, s, kind)[-1]), "slope": slope, "false_exponents": []}
            for factor in [0.5, 0.8]:
                wrong = s * factor if kind == "lower" else s / factor
                accepted, wrong_slope = bounded(quotients(data, wrong, kind), sizes)
                predicted = abs(1 / wrong - 1 / s)
                rejected = not accepted and abs(wrong_slope - predicted) <= 0.03
                good = good and rejected
                entry["false_exponents"].append({"s": wrong, "slope": wrong_slope, "predicted_slope": predicted,
                                                 "ratio_at_largest_N": float(quotients(data, wrong, kind)[-1]),
                                                 "rejected": rejected})
            entry["ok"] = good
            extremal_ok = extremal_ok and good
            families[f"{kind}, {family}{'' if m is None else f', blocks of length {m}'}, r = {r}"] = entry
out["extremal_families"] = {"ok": bool(extremal_ok), "families": families}

# 6. Schatten classes: the norm of signed diagonal sums, and the variational formula
t, q, N = 3.0, 2.0, 12
sv = np.linalg.svd(np.diag(rng.choice([-1.0, 1.0], N)), compute_uv=False)
e1 = abs(np.sum(sv ** t) ** (1 / t) - N ** (1 / t))
A = rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6))
U, s6, Vh = np.linalg.svd(A)
norm = np.sum(s6 ** t) ** (1 / t)
attained = np.sum(np.abs(np.diag(U.conj().T @ A @ Vh.conj().T)) ** t) ** (1 / t)
unit = lambda: np.linalg.qr(rng.standard_normal((6, 6)) + 1j * rng.standard_normal((6, 6)))[0]
best = max(np.sum(np.abs(np.diag(unit().conj().T @ A @ unit())) ** t) ** (1 / t) for _ in range(4000))
record("schatten", e1 < 1e-10 and abs(attained - norm) < 1e-9 and best <= norm + 1e-9,
       diagonal_error=float(e1), attained_error=float(abs(attained - norm)), random_over_norm=float(best / norm),
       cotype_constant_lower_bound=N ** (1 / q - 1 / t))

# 7. short intervals on the line: || D_J f ||_p tends to zero with |J|
x = np.linspace(-4000, 4000, 1600001)
vals = []
for h in [1.0, 0.1, 0.01]:
    g = np.where(x == 0, h, np.sin(np.pi * h * x) / np.where(x == 0, 1, np.pi * x))
    vals.append(float((np.sum(np.abs(g) ** 2) * (x[1] - x[0])) ** 0.5))
record("short_intervals", vals[0] > vals[1] > vals[2] and abs(vals[1] / vals[0] - 10 ** -0.5) < 0.02, norms=vals)

ok = all(v["ok"] for v in out.values())
out["all_ok"] = ok
Path(__file__).with_name("interval_decompositions_endpoint_extrapolation_and_rubio_cotype_verification.json").write_text(
    json.dumps(out, indent=1) + "\n")
print(json.dumps(out, indent=1))
sys.exit(0 if ok else 1)
