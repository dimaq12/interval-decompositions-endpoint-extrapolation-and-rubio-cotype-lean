# Endpoint extrapolation of interval decompositions in Banach spaces, and necessary conditions for inequalities of Rubio de Francia type

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/interval_decompositions_endpoint_extrapolation_and_rubio_cotype.pdf` by Dmitry Serikov.

The subject is the frequency decompositions of C. Deng, E. Lorist and M. Veraar, *Strongly Kreiss bounded operators in UMD
Banach spaces* (arXiv:2311.01436), and the inequality of Rubio de Francia type in their paper *Operator-valued Fourier
multipliers of bounded s-variation* (arXiv:2601.04803). A Banach space `X` has lower `ℓ^q(L^p)` decompositions if
`(∑_J ‖D_J f‖_p^q)^(1/q) ≤ L ‖f‖_p` for all partitions of `ℤ` into intervals `J` and all trigonometric polynomials `f` with
coefficients in `X`, and upper decompositions if `‖f‖_p ≤ U (∑_J ‖D_J f‖_p^q)^(1/q)`.

## Results

Let `X` be a complex Banach space, `1 < p, r < ∞` and `θ = min(p/r, p'/r')`.

* **Lower decompositions** (`HasLower.extrapolate`). For `1 ≤ q ≤ ∞`: lower `ℓ^q(L^p)` decompositions imply lower
  `ℓ^{q/θ}(L^r)` decompositions. The hypothesis forces `q ≥ max(p, p')` and (by Bourgain's theorem) that `X` is UMD; the proof does
  not use the UMD characterisation.
* **Upper decompositions** (`HasUpper.extrapolate`). For `1 < q < ∞` and `s' = q'/θ`: if the Riesz projection is bounded on
  `L^p(X)`, then upper `ℓ^q(L^p)` decompositions imply upper `ℓ^s(L^r)` decompositions.
* **Riesz projection** (`RieszBounded.exponent`). If the Riesz projection is bounded on `L^p(X)` for one `1 < p < ∞`, then it is
  bounded for all of them. This is classical.
* **The line** (`lowerLine_iff_lowerPartition`, `upperLine_iff_upperPartition`). For `1 < p < ∞`, `1 ≤ q ≤ ∞`, the decompositions
  for all partitions of `ℝ` into intervals of positive length and for all partitions of `ℤ` into intervals are equivalent, with
  equal constants. On the line all functions with a smooth compactly supported Fourier transform are considered; both this class
  and the restriction to intervals of positive length are choices made here. If one-point intervals are admitted, the upper
  estimate fails in every nonzero space (`not_upper_all_partitions`).
* **Inequalities of Rubio de Francia type** (`HasRubio.rieszBounded`, `HasRubio.hasCotype`). If
  `‖(∑_i ‖D_{J_i} f‖^q)^(1/q)‖_{L^p(ℝ)} ≤ C ‖f‖_{L^p(ℝ; X)}` for all finite families of disjoint bounded intervals, `0 < q < ∞`,
  then the Riesz projection is bounded on `L^p(X)` and `X` has cotype `q`. Both facts are due to Deng, Lorist and Veraar.
* **Schatten classes** (`schatten_not_cotype`, `schatten_not_rubio`). If `H` is an infinite-dimensional complex Hilbert space,
  `1 ≤ t < ∞` and `0 < q < t`, then `S^t(H)` has no cotype `q`, and the inequality above fails for `X = S^t(H)`, all `1 < p < ∞`
  and all `C`. For `q < 2` this holds in every nonzero space; on paper the inequality also fails for `1 < t < 2` and `q < t'`.

Relation to the problems of arXiv:2311.01436:

* Problem 5.4 asks whether the extrapolation result of that paper (Proposition 2.6, for UMD spaces and exponents `θ` strictly
  below the minimum) holds for `θ` equal to the minimum. The part on lower decompositions is proved here without using the UMD
  characterisation (with `q = ∞` added); the part on upper decompositions with the boundedness of the Riesz projection in place of
  the UMD property.
* Problem 5.2 asks whether the decompositions are equivalent to their counterparts on `ℝ`. The equivalence is proved for the
  definition described above and `1 < p < ∞`.

Both problems were treated in
[unconditional-stein-umd-and-fourier-decompositions-lean](https://github.com/dimaq12/unconditional-stein-umd-and-fourier-decompositions-lean)
(doi:10.5281/zenodo.25546005), with proofs on paper only for the endpoint, for infinite partitions of the line and for `q = ∞` on
the line.

## Scope

* By theorems of Burkholder and Bourgain the boundedness of the Riesz projection on `L^p(X)` is equivalent to the UMD property.
  This is not proved here. The formal statement for upper decompositions has the hypothesis `RieszBounded X p`; no theorem from
  the literature is a hypothesis of a formal statement.
* The formal extrapolation theorems assert the existence of a constant for each space `X`. That it depends only on the exponents
  and the constants of the hypotheses follows from the proof on paper and is not part of the formal statement.
* Problem 1 of arXiv:2601.04803 asks for a characterisation of the inequality of Rubio de Francia type, or of its converse. The
  results here are necessary conditions only. For Schatten classes `S^t(H)` (`1 < t < ∞`, `t ≠ 2`), the inequality fails for all
  `q < max(t, t')` (for `q < t` formalised here via cotype, and for `1 < t < 2`, `q < t'` proved on paper here and in
  doi:10.5281/zenodo.25546656), and it holds for `q > max(t, t')` and `p > q'` (and for `t = q = 2`). The endpoint
  `q = max(t, t')` is not decided.
* The property `LPR_p`, with a randomised sum in place of the `ℓ^q` sum, is not treated.

## Modules

| Module | Content |
|---|---|
| `Circle` | bounded functions on the circle, Fourier coefficients, convolution, Fejér kernels |
| `Dyadic` | dyadic means, maximal function, sharp function, the inequality of Fefferman and Stein |
| `CalderonZygmund` | weak type (1,1) and bounded mean oscillation for the Abel means of the Riesz projection |
| `Decompositions` | the definitions; reduction of partitions of `ℤ` to finite families |
| `IntervalEstimates` | weak type (1,1) for the projections onto intervals, and their two ends |
| `Necessity` | lower `ℓ^q(L^p)` decompositions of a nonzero space require `q ≥ p` |
| `Extrapolation` | the theorem on lower decompositions |
| `Duality` | the theorem on upper decompositions |
| `LineTransference` | the circle and the line for finite families, `0 < q ≤ ∞` |
| `LinePartitions` | arbitrary partitions of the line |
| `Signs`, `KahaneKhintchine` | averages over signs and the Kahane–Khintchine inequality |
| `Rubio` | the contraction principle, necessity of the Riesz projection and of cotype |
| `Schatten` | the Schatten classes and their cotype |

`Signs`, `KahaneKhintchine` and parts of `Decompositions` and `LineTransference` are adapted from the repository named above;
`RubioBound.coefficients` repeats `rubioDeFrancia_coefficients` from
[bounded-svariation-multipliers-lean](https://github.com/dimaq12/bounded-svariation-multipliers-lean) (doi:10.5281/zenodo.25546656).
The library [TauCeti](https://github.com/TauCetiProject/TauCeti) (revision `0147d866`) contains independent formal treatments of
cotype, UMD spaces, Kahane's inequality, Calderón–Zygmund operators, de Leeuw transference
(`Analysis/Fourier/Multiplier/DeLeeuw.lean`), interval Fourier projections (`Analysis/Fourier/RieszTransform/Hilbert/Interval.lean`),
the Riesz projection (`Analysis/Fourier/RieszTransform/RieszProjection.lean`), Fourier type (`Analysis/Fourier/FourierType/*`),
and Schatten ideals (`Analysis/OperatorIdeal/Family/Schatten*.lean`); nothing here depends on it.

The Schatten norm is defined by `‖A‖_t = sup (∑_i |⟨f_i, A e_i⟩|^t)^(1/t)` over finite orthonormal families, and
`schattenENorm_finiteRank` shows that for operators of finite rank it is the `ℓ^t` norm of the singular values. The agreement with
the usual Schatten class for operators of infinite rank is discussed in the paper and not formalised.

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py
```

The last command compares the declarations in the compiled library with `AxiomAudit.lean` and with the names annotated in the
paper; there are 487 of them. The checks in
`scripts/verify_interval_decompositions_endpoint_extrapolation_and_rubio_cotype.py` need NumPy >= 2.0, and their output is stored next to
them. They include two extremal families for which the exponents of the extrapolation theorems are attained, and false exponents
which the same test must reject. They are floating-point illustrations; none of them is part of a proof.

## License

Apache-2.0.
