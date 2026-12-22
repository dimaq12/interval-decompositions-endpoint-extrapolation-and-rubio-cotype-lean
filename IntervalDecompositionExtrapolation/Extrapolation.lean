import IntervalDecompositionExtrapolation.IntervalEstimates
import IntervalDecompositionExtrapolation.Necessity

/-!
# Endpoint extrapolation of lower decompositions

If a Banach space has lower `ℓ^q (L^p)` decompositions, then it has lower `ℓ^{q/θ} (L^r)` decompositions
with the sharp exponent `θ = min (p / r) (p' / r')`.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Minkowski's inequality -/

theorem sum_lintegral_le {ι : Type*} (s : Finset ι) (μ : Measure ℝ) (f : ι → ℝ → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [sum_insert hi]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

theorem seqNorm_ne_top {n : ℕ} {q : ℝ≥0∞} {u : Fin n → ℝ≥0∞} (hu : ∀ i, u i ≠ ⊤) : seqNorm q u ≠ ⊤ := by
  unfold seqNorm
  split_ifs with h
  · refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hu i : ∑ i, u i ≠ ⊤) (iSup_le fun i => ?_)
    exact single_le_sum (f := u) (fun _ _ => zero_le) (mem_univ i)
  · rw [tsum_fintype]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hu i))

/-- Minkowski's inequality for integrals of finite families.  No measurability is needed. -/
theorem seqNorm_lintegral_le {n : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q) (μ : Measure ℝ) (g : Fin n → ℝ → ℝ≥0∞)
    (hg : ∀ i, ∫⁻ x, g i x ∂μ ≠ ⊤) :
    seqNorm q (fun i => ∫⁻ x, g i x ∂μ) ≤ ∫⁻ x, seqNorm q (fun i => g i x) ∂μ := by
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [seqNorm_top]
    exact iSup_le fun i => lintegral_mono fun x => le_iSup (fun i => g i x) i
  set s := q.toReal with hs
  have hs1 : 1 ≤ s := by rw [hs, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqt hq
  simp only [seqNorm_of_ne_top hqt, tsum_fintype, ← hs]
  rcases hs1.eq_or_lt with h1 | h1
  · rw [← h1]; simp only [ENNReal.rpow_one, one_div, inv_one]
    exact sum_lintegral_le _ _ _
  set b : Fin n → ℝ≥0∞ := fun i => ∫⁻ x, g i x ∂μ with hb
  set S := ∑ i, b i ^ s with hS
  have hs0 : 0 < s := by linarith
  have hSt : S ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => ENNReal.rpow_ne_top_of_nonneg hs0.le (hg i)
  rcases eq_or_ne S 0 with h0 | h0
  · rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
  have hc : (Real.conjExponent s).HolderConjugate s := (Real.HolderConjugate.conjExponent h1).symm
  set s' := Real.conjExponent s with hs'
  have hs'0 : 0 < s' := hc.pos
  have hinv : 1 / s' + 1 / s = 1 := by simpa [one_div] using hc.inv_add_inv_eq_one
  have hmul : (s - 1) * s' = s := hc.symm.sub_one_mul_conj
  have hc0 : S ^ (1 / s') ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h0, hSt]
  have hct : S ^ (1 / s') ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hSt
  have key : S ^ (1 / s') * S ^ (1 / s) ≤ S ^ (1 / s') * ∫⁻ x, (∑ i, g i x ^ s) ^ (1 / s) ∂μ := by
    calc S ^ (1 / s') * S ^ (1 / s) = S := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hinv, ENNReal.rpow_one]
      _ = ∑ i, b i ^ (s - 1) * ∫⁻ x, g i x ∂μ := by
          refine sum_congr rfl fun i _ => ?_
          change b i ^ s = b i ^ (s - 1) * b i
          conv_rhs => rw [← ENNReal.rpow_one (b i), ← ENNReal.rpow_mul, one_mul,
            ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      _ ≤ ∑ i, ∫⁻ x, b i ^ (s - 1) * g i x ∂μ := sum_le_sum fun i _ => lintegral_const_mul_le _ _
      _ ≤ ∫⁻ x, ∑ i, b i ^ (s - 1) * g i x ∂μ := sum_lintegral_le _ _ _
      _ ≤ ∫⁻ x, S ^ (1 / s') * (∑ i, g i x ^ s) ^ (1 / s) ∂μ := by
          refine lintegral_mono fun x => ?_
          refine (ENNReal.inner_le_Lp_mul_Lq univ (fun i => b i ^ (s - 1)) (fun i => g i x) hc).trans (le_of_eq ?_)
          simp only [← ENNReal.rpow_mul, hmul]; rfl
      _ = _ := lintegral_const_mul' _ _ hct
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 key

/-- The combination of Minkowski's inequality with a lower estimate at every level. -/
theorem seqNorm_layers_le {n : ℕ} {q : ℝ≥0∞} {p : ℝ} (hp : 0 < p) (hpq : ENNReal.ofReal p ≤ q)
    {w v : ℝ → ℝ≥0∞} {u : Fin n → ℝ → ℝ≥0∞} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ σ, seqNorm q (fun i => u i σ) ≤ K * v σ)
    (hfin : ∫⁻ σ in Set.Ioi (0 : ℝ), w σ * v σ ^ p ≠ ⊤) :
    seqNorm (q / ENNReal.ofReal p) (fun i => ∫⁻ σ in Set.Ioi (0 : ℝ), w σ * u i σ ^ p) ≤
      K ^ p * ∫⁻ σ in Set.Ioi (0 : ℝ), w σ * v σ ^ p := by
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hq0 : q ≠ 0 := fun h0 => hp' (le_antisymm (h0 ▸ hpq) zero_le)
  have hq1 : 1 ≤ q / ENNReal.ofReal p := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp') (Or.inl ENNReal.ofReal_ne_top), one_mul]; exact hpq
  have hq2 : q / ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hq3 : q / ENNReal.ofReal p * ENNReal.ofReal p = q := ENNReal.div_mul_cancel hp' ENNReal.ofReal_ne_top
  have hKp : K ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hK
  have h1 : ∀ i, ∫⁻ σ in Set.Ioi (0 : ℝ), w σ * u i σ ^ p ≤ K ^ p * ∫⁻ σ in Set.Ioi (0 : ℝ), w σ * v σ ^ p := by
    intro i
    rw [← lintegral_const_mul' _ _ hKp]
    refine lintegral_mono fun σ => ?_
    calc w σ * u i σ ^ p ≤ w σ * (K * v σ) ^ p := by
          gcongr; exact (le_seqNorm hq0 (fun i => u i σ) i).trans (h σ)
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; ring
  refine (seqNorm_lintegral_le hq1 _ _ fun i => ne_top_of_le_ne_top (ENNReal.mul_ne_top hKp hfin) (h1 i)).trans ?_
  rw [← lintegral_const_mul' _ _ hKp]
  refine lintegral_mono fun σ => ?_
  rw [seqNorm_const_mul hq2, seqNorm_rpow hq2 hp, hq3]
  calc w σ * seqNorm q (fun i => u i σ) ^ p ≤ w σ * (K * v σ) ^ p := by gcongr; exact h σ
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]; ring

/-! ### The exponents `r < p` -/

theorem optimise {r p x A β c₁ c₂ : ℝ} (hr : 1 < r) (hrp : r < p) (hx : 0 ≤ x) (hA : 0 < A) (hβ : 0 ≤ β)
    (h1 : 0 < c₁) (h2 : 0 < c₂)
    (h : ∀ τ : ℝ, 0 < τ → x ≤ τ ^ (r - 1) * (c₁ * A) + τ ^ (r - p) * (c₂ * β)) :
    x ^ ((p - 1) / (r - 1)) ≤ 2 * c₂ * (2 * c₁) ^ ((p - 1) / (r - 1) - 1) * A ^ ((p - 1) / (r - 1) - 1) * β := by
  have hr1 : 0 < r - 1 := by linarith
  have hκ : 0 < (p - 1) / (r - 1) := div_pos (by linarith) hr1
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hκ.ne']; positivity
  set y := x / (2 * c₁ * A) with hy
  have hy0 : 0 < y := by positivity
  have h3 := h (y ^ (1 / (r - 1))) (by positivity)
  have e1 : (y ^ (1 / (r - 1))) ^ (r - 1) = y := by
    rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hr1.ne', Real.rpow_one]
  have e2 : (y ^ (1 / (r - 1))) ^ (r - p) = (y ^ ((p - 1) / (r - 1) - 1))⁻¹ := by
    rw [← Real.rpow_mul hy0.le, ← Real.rpow_neg hy0.le]
    congr 1; field_simp; ring
  have e3 : y * (c₁ * A) = x / 2 := by rw [hy]; field_simp
  rw [e1, e2, e3] at h3
  have h4 : x / 2 ≤ (y ^ ((p - 1) / (r - 1) - 1))⁻¹ * (c₂ * β) := by linarith
  have hyp : 0 < y ^ ((p - 1) / (r - 1) - 1) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hyp] at h4
  have e4 : y ^ ((p - 1) / (r - 1) - 1) =
      x ^ ((p - 1) / (r - 1) - 1) / ((2 * c₁) ^ ((p - 1) / (r - 1) - 1) * A ^ ((p - 1) / (r - 1) - 1)) := by
    rw [hy, Real.div_rpow h0.le (by positivity), Real.mul_rpow (by positivity) hA.le]
  have e5 : x ^ ((p - 1) / (r - 1)) = x * x ^ ((p - 1) / (r - 1) - 1) := by
    nth_rewrite 2 [← Real.rpow_one x]
    rw [← Real.rpow_add h0]; congr 1; ring
  rw [e4, mul_div_assoc', div_le_iff₀ (by positivity)] at h4
  rw [e5]
  nlinarith [h4]

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem measurable_lintegral_high {f : ℝ → X} (p : ℝ) (hp : 0 < p) :
    Measurable fun σ : ℝ => ∫⁻ t, ‖high σ f t‖ₑ ^ p ∂circ := by
  refine Antitone.measurable fun σ σ' h => lintegral_mono fun t => ?_
  simp only
  rw [enorm_high_rpow hp, enorm_high_rpow hp]
  exact Set.indicator_le_indicator_of_subset (fun t ht => lt_of_le_of_lt h ht) (fun _ => zero_le) t

theorem chebyshev_rpow {p : ℝ} (hp : 0 < p) {F : ℝ → X} (hF : StronglyMeasurable F) {l : ℝ≥0∞} (hl0 : l ≠ 0)
    (hl : l ≠ ⊤) : circ {t | l < ‖F t‖ₑ} ≤ (l ^ p)⁻¹ * ∫⁻ t, ‖F t‖ₑ ^ p ∂circ := by
  have h0 : l ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hl0, hl]
  have ht : l ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le hl
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_lintegral (hF.eNorm.pow_const p) (l ^ p))
  gcongr l ^ p * circ ?_
  exact fun t h => ENNReal.rpow_le_rpow (le_of_lt h) hp.le

variable [CompleteSpace X]

theorem SingleBound.level {p r : ℝ} (hr : 1 < r) (hrp : r < p) {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : SingleBound X p C)
    (a b : ℤ) {N : ℕ} {f : ℝ → X} (hf : Step N f) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ t, ‖part (Ico a b) f t‖ₑ ^ r ∂circ ≤
      ENNReal.ofReal (τ ^ (r - 1)) * (ENNReal.ofReal (r * 2 * (r - 1)⁻¹) * (8 * weakConst p C) * ∫⁻ t, ‖f t‖ₑ ^ r ∂circ) +
      ENNReal.ofReal (τ ^ (r - p)) * (ENNReal.ofReal (r * 2 ^ p) *
        ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) * ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ) := by
  have hr0 : 0 < r := by linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set W := 8 * weakConst p C with hW
  have hWt : W ≠ ⊤ := ENNReal.mul_ne_top (by simp) (weakConst_ne_top hp1 hC)
  set D := part (Ico a b) f with hD
  have hDB : Bd D := bd_part _ _
  have hτ' : ENNReal.ofReal τ ≠ 0 := by simpa using hτ
  set G : ℝ → ℝ≥0∞ := fun t => ‖D t‖ₑ / ENNReal.ofReal τ with hG
  have hGm : Measurable G := hDB.meas.eNorm.div_const _
  have e1 : ∫⁻ t, ‖D t‖ₑ ^ r ∂circ = ENNReal.ofReal (τ ^ r) * ∫⁻ t, G t ^ r ∂circ := by
    rw [← lintegral_const_mul _ (hGm.pow_const r)]
    refine lintegral_congr fun t => ?_
    rw [← ENNReal.ofReal_rpow_of_pos hτ, ← ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hG]
    simp only
    rw [ENNReal.mul_div_cancel hτ' ENNReal.ofReal_ne_top]
  have hlev : ∀ σ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - 1)) * circ {t | ENNReal.ofReal σ < G t} ≤
      ENNReal.ofReal (2 / τ) * W * (ENNReal.ofReal (σ ^ (r - 1 - 1)) * ∫⁻ t, ‖high σ f t‖ₑ ^ (1 : ℝ) ∂circ) +
      ENNReal.ofReal ((2 / τ) ^ p) * (ENNReal.ofReal (σ ^ (r - p - 1)) * ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ) := by
    intro σ hσ
    have hσ0 : (0 : ℝ) < σ := hσ
    set l := ENNReal.ofReal (σ * τ / 2) with hl
    have hl0 : l ≠ 0 := by simpa [hl] using by positivity
    have hlt : l ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsub : {t | ENNReal.ofReal σ < G t} ⊆
        {t | l < ‖part (Ico a b) (high σ f) t‖ₑ} ∪ {t | l < ‖part (Ico a b) (low σ f) t‖ₑ} := by
      intro t ht
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
      have h1 : D t = part (Ico a b) (low σ f) t + part (Ico a b) (high σ f) t := by
        rw [hD, ← part_add (hf.low σ).toBd (hf.high σ).toBd]
        congr 1; funext s; exact low_add_high σ f s
      have h2 : ‖D t‖ₑ ≤ ENNReal.ofReal σ * ENNReal.ofReal τ := by
        rw [h1]
        refine (eNorm_add_le _ _).trans ((add_le_add hcon.2 hcon.1).trans (le_of_eq ?_))
        rw [hl, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hσ0.le]
        congr 1; ring
      have ht' : ENNReal.ofReal σ < G t := ht
      refine absurd ht' (not_lt.2 ?_)
      exact ENNReal.div_le_of_le_mul h2
    have h3 : circ {t | l < ‖part (Ico a b) (high σ f) t‖ₑ} ≤ l⁻¹ * (W * ∫⁻ t, ‖high σ f t‖ₑ ∂circ) := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl hlt), mul_comm]
      exact h.weak hp1 a b (hf.high σ) l
    have h4 := chebyshev_rpow hp0 (bd_part (Ico a b) (low σ f)).meas hl0 hlt
    have e2 : ENNReal.ofReal (σ ^ (r - 1)) * l⁻¹ = ENNReal.ofReal (2 / τ) * ENNReal.ofReal (σ ^ (r - 1 - 1)) := by
      rw [hl, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hσ0.ne' (r - 1)]
      congr 1; field_simp
    have e3 : ENNReal.ofReal (σ ^ (r - 1)) * (l ^ p)⁻¹ =
        ENNReal.ofReal ((2 / τ) ^ p) * ENNReal.ofReal (σ ^ (r - p - 1)) := by
      rw [hl, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show r - p - 1 = r - 1 - p by ring, Real.rpow_sub hσ0 (r - 1) p, Real.div_rpow (by positivity) hτ.le,
        Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow hσ0.le hτ.le]
      field_simp
    simp only [ENNReal.rpow_one]
    calc _ ≤ ENNReal.ofReal (σ ^ (r - 1)) * (l⁻¹ * (W * ∫⁻ t, ‖high σ f t‖ₑ ∂circ) +
          (l ^ p)⁻¹ * ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ) := by
          gcongr
          exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add h3 h4))
      _ = (ENNReal.ofReal (σ ^ (r - 1)) * l⁻¹) * (W * ∫⁻ t, ‖high σ f t‖ₑ ∂circ) +
          (ENNReal.ofReal (σ ^ (r - 1)) * (l ^ p)⁻¹) * ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ := by ring
      _ = _ := by rw [e2, e3]; ring
  have hm1 : Measurable fun σ : ℝ => ENNReal.ofReal (2 / τ) * W *
      (ENNReal.ofReal (σ ^ (r - 1 - 1)) * ∫⁻ t, ‖high σ f t‖ₑ ^ (1 : ℝ) ∂circ) :=
    ((measurable_ofReal_rpow _).mul (measurable_lintegral_high 1 one_pos)).const_mul _
  rw [e1, layer hr0 hGm fun t => ENNReal.div_ne_top eNorm_ne_top hτ']
  calc _ ≤ ENNReal.ofReal (τ ^ r) * (ENNReal.ofReal r * (ENNReal.ofReal (2 / τ) * W *
        (ENNReal.ofReal (r - 1)⁻¹ * ∫⁻ t, ‖f t‖ₑ ^ r ∂circ) + ENNReal.ofReal ((2 / τ) ^ p) *
          ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
            ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ)) := by
        gcongr
        refine (setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall hlev)).trans ?_
        rw [lintegral_add_left hm1, lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWt),
          lintegral_high one_pos hr hf.toBd, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = (ENNReal.ofReal (τ ^ r) * ENNReal.ofReal r * ENNReal.ofReal (2 / τ) * ENNReal.ofReal (r - 1)⁻¹) *
          (W * ∫⁻ t, ‖f t‖ₑ ^ r ∂circ) + (ENNReal.ofReal (τ ^ r) * ENNReal.ofReal r * ENNReal.ofReal ((2 / τ) ^ p)) *
          ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
            ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ := by ring
    _ = _ := by
        have hr1 : 0 < r - 1 := by linarith
        have e4 : ENNReal.ofReal (τ ^ r) * ENNReal.ofReal r * ENNReal.ofReal (2 / τ) * ENNReal.ofReal (r - 1)⁻¹ =
            ENNReal.ofReal (τ ^ (r - 1)) * ENNReal.ofReal (r * 2 * (r - 1)⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hτ.ne']
          congr 1; field_simp
        have e5 : ENNReal.ofReal (τ ^ r) * ENNReal.ofReal r * ENNReal.ofReal ((2 / τ) ^ p) =
            ENNReal.ofReal (τ ^ (r - p)) * ENNReal.ofReal (r * 2 ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hτ, Real.div_rpow (by norm_num) hτ.le]
          congr 1; field_simp
        rw [e4, e5]; ring

/-- The estimate for a single interval in terms of the lower truncations. -/
theorem SingleBound.low_branch {p r : ℝ} (hr : 1 < r) (hrp : r < p) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : SingleBound X p C) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (a b : ℤ) (N : ℕ) (f : ℝ → X), Step N f →
      (∫⁻ t, ‖part (Ico a b) f t‖ₑ ^ r ∂circ) ^ ((p - 1) / (r - 1)) ≤
        K * (∫⁻ t, ‖f t‖ₑ ^ r ∂circ) ^ ((p - 1) / (r - 1) - 1) *
          ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
            ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hκ1 : 1 < (p - 1) / (r - 1) := by rw [lt_div_iff₀ hr1]; linarith
  set c₁ := ENNReal.ofReal (r * 2 * (r - 1)⁻¹) * (8 * weakConst p C) with hc₁
  set c₂ := ENNReal.ofReal (r * 2 ^ p) with hc₂
  have h1t : c₁ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by simp) (weakConst_ne_top hp1 hC))
  have h1p : 0 < c₁.toReal := by
    refine ENNReal.toReal_pos (mul_ne_zero ?_ (mul_ne_zero (by simp) ?_)) h1t
    · have : 0 < r * 2 * (r - 1)⁻¹ := by positivity
      simpa using this
    · unfold weakConst; simp
  have h2p : 0 < c₂.toReal := by rw [hc₂, ENNReal.toReal_ofReal (by positivity)]; positivity
  refine ⟨ENNReal.ofReal (2 * c₂.toReal * (2 * c₁.toReal) ^ ((p - 1) / (r - 1) - 1)), ENNReal.ofReal_ne_top,
    fun a b N f hf => ?_⟩
  set x := ∫⁻ t, ‖part (Ico a b) f t‖ₑ ^ r ∂circ with hx
  set A := ∫⁻ t, ‖f t‖ₑ ^ r ∂circ with hA
  set β := ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
    ∫⁻ t, ‖part (Ico a b) (low σ f) t‖ₑ ^ p ∂circ with hβ
  have hxt : x ≠ ⊤ := by
    rw [hx, ← circleNorm_rpow hr0 (bd_part _ _).meas]
    exact ENNReal.rpow_ne_top_of_nonneg hr0.le ((bd_part _ _).circleNorm_ne_top hr0)
  have hAt : A ≠ ⊤ := by
    rw [hA, ← circleNorm_rpow hr0 hf.meas]
    exact ENNReal.rpow_ne_top_of_nonneg hr0.le (hf.toBd.circleNorm_ne_top hr0)
  have hCp : C ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hC
  have hβA : β ≤ C ^ p * (ENNReal.ofReal (p - r)⁻¹ * A) := by
    rw [hA, ← lintegral_low hr0 hrp hf.toBd, ← lintegral_const_mul' _ _ hCp]
    refine lintegral_mono fun σ => ?_
    have h1 := ENNReal.rpow_le_rpow (h a b (low σ f) (hf.low σ).toBd) hp0.le
    rw [circleNorm_rpow hp0 (bd_part _ _).meas, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      circleNorm_rpow hp0 (hf.low σ).meas] at h1
    calc _ ≤ ENNReal.ofReal (σ ^ (r - p - 1)) * (C ^ p * ∫⁻ t, ‖low σ f t‖ₑ ^ p ∂circ) := by gcongr
      _ = _ := by ring
  have hβt : β ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top hCp (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt)) hβA
  have hlev : ∀ τ : ℝ, 0 < τ → x.toReal ≤ τ ^ (r - 1) * (c₁.toReal * A.toReal) + τ ^ (r - p) * (c₂.toReal * β.toReal) := by
    intro τ hτ
    have h1 := h.level hr hrp hC a b hf hτ
    rw [← hx, ← hA, ← hβ, ← hc₁, ← hc₂] at h1
    have h2t : c₂ ≠ ⊤ := ENNReal.ofReal_ne_top
    have h3 := ENNReal.toReal_mono (by finiteness) h1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h3
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hτ.le _)] using h3
  have hκ0 : 0 < (p - 1) / (r - 1) := by linarith
  rcases eq_or_ne A 0 with hA0 | hA0
  · -- the function vanishes almost everywhere
    have hβ0 : β = 0 := le_antisymm (by simpa [hA0] using hβA) zero_le
    have hx0 : x.toReal = 0 := by
      have h1 : ∀ τ : ℝ, 0 < τ → x.toReal ≤ 0 := fun τ hτ => by
        have := hlev τ hτ
        simpa [hA0, hβ0] using this
      exact le_antisymm (h1 1 one_pos) ENNReal.toReal_nonneg
    have : x = 0 := ((ENNReal.toReal_eq_zero_iff _).1 hx0).resolve_right hxt
    rw [this, ENNReal.zero_rpow_of_pos hκ0]; exact zero_le
  · have hA1 : 0 < A.toReal := ENNReal.toReal_pos hA0 hAt
    have key := optimise hr hrp ENNReal.toReal_nonneg hA1 ENNReal.toReal_nonneg h1p h2p hlev
    rw [← ENNReal.ofReal_toReal hxt, ← ENNReal.ofReal_toReal hAt, ← ENNReal.ofReal_toReal hβt,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hκ0.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal key

/-! ### The exponents `r > p` -/

omit [CompleteSpace X] in
theorem integral_endPart [CompleteSpace X] (e c : ℤ) (he : e = 1 ∨ e = -1) {l : ℕ} (hl : 0 < l) (f : ℝ → X) :
    ‖∫ t, endPart e c l f t ∂circ‖ₑ ≤ ‖coef f c‖ₑ := by
  have hi : ∀ n ∈ range l, Integrable (fun t : ℝ => (endCoef l n : ℂ) • (expi ((e * n : ℤ) * t) • coef f (c + e * n)))
      circ := fun n _ => (((bd_const (coef f (c + e * n))).expi_smul ((e * n : ℤ) : ℝ)).const_smul _).integrable
  have h1 : ∫ t, endPart e c l f t ∂circ = (endCoef l 0 : ℂ) • coef f c := by
    simp only [endPart]
    rw [integral_finsetSum _ hi, sum_eq_single_of_mem 0 (mem_range.2 hl)]
    · rw [integral_smul, integral_smul_const, integral_expi_int]; simp
    · intro n _ hn
      rw [integral_smul, integral_smul_const, integral_expi_int, if_neg, zero_smul, smul_zero]
      rcases he with rfl | rfl <;> omega
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : ‖(endCoef l 0 : ℂ)‖ ≤ 1 := by
    have h3 : (1 / 2 : ℝ) / l ≤ 1 / 2 := div_le_self (by norm_num) hl1
    have h4 : 0 ≤ (1 / 2 : ℝ) / l := by positivity
    have h5 : endCoef l 0 = 1 - 1 / 2 / l := by simp [endCoef]
    rw [Complex.norm_real, Real.norm_eq_abs, h5, abs_le]
    constructor <;> linarith
  rw [h1, ← ofReal_norm, ← ofReal_norm, norm_smul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) h2)

/-- The estimate for one end of a projection in terms of the upper truncations. -/
theorem SingleBound.high_branch {p r : ℝ} (hp : 1 < p) (hpr : p < r) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : SingleBound X p C) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (a : ℤ) (l : ℕ) (_ : 0 < l) (e c : ℤ)
      (_ : e = 1 ∧ c = a ∨ e = -1 ∧ c = a + l - 1) (N : ℕ) (f : ℝ → X), Step N f →
      circleNorm r (endPart e c l f) ≤ K * (∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
            ∫⁻ t, ‖part (Ico a (a + l)) (high σ f) t‖ₑ ^ p ∂circ) ^ (1 / r) + ‖coef f c‖ₑ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  set c₀ : ℝ≥0∞ := 8 * C + 52 with hc₀
  have hc₀t : c₀ ≠ ⊤ := by finiteness
  have hc₀1 : 1 ≤ c₀ := le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 52) le_add_self
  have hc₀0 : c₀ ≠ 0 := (lt_of_lt_of_le zero_lt_one hc₀1).ne'
  set K₀ : ℝ≥0∞ := fsConst r * ((3 * c₀) ^ r * ENNReal.ofReal r) with hK₀
  have hK₀t : K₀ ≠ ⊤ := ENNReal.mul_ne_top (fsConst_ne_top hr0) (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hr0.le (ENNReal.mul_ne_top (by simp) hc₀t)) ENNReal.ofReal_ne_top)
  refine ⟨K₀ ^ (1 / r), ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₀t, fun a l hl e c hec N f hf => ?_⟩
  have he : e = 1 ∨ e = -1 := hec.imp And.left And.left
  set F := endPart e c l f with hF
  have hFB : Bd F := bd_endPart _ _ _ _
  set γ := ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) *
    ∫⁻ t, ‖part (Ico a (a + l)) (high σ f) t‖ₑ ^ p ∂circ with hγ
  have h3c : 3 * c₀ ≠ 0 := mul_ne_zero (by simp) hc₀0
  have h3t : 3 * c₀ ≠ ⊤ := ENNReal.mul_ne_top (by simp) hc₀t
  have hsharp : ∀ M, ∫⁻ t, sharp M F t ^ r ∂circ ≤ (3 * c₀) ^ r * ENNReal.ofReal r * γ := by
    intro M
    set G : ℝ → ℝ≥0∞ := fun t => sharp M F t / (3 * c₀) with hG
    have hGm : Measurable G := (measurable_sharp M F).div_const _
    have e1 : ∫⁻ t, sharp M F t ^ r ∂circ = (3 * c₀) ^ r * ∫⁻ t, G t ^ r ∂circ := by
      rw [← lintegral_const_mul _ (hGm.pow_const r)]
      refine lintegral_congr fun t => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le, hG]
      simp only
      rw [ENNReal.mul_div_cancel h3c h3t]
    rw [e1, layer hr0 hGm fun t => ENNReal.div_ne_top (sharp_ne_top hFB M t) h3c, mul_assoc]
    gcongr (3 * c₀) ^ r * (ENNReal.ofReal r * ?_)
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun σ hσ => ?_)
    have hσ0 : (0 : ℝ) < σ := hσ
    have hσ' : ENNReal.ofReal σ ≠ 0 := by simpa using hσ0
    set FH := endPart e c l (high σ f) with hFH
    set FL := endPart e c l (low σ f) with hFL
    have hFHL : F = fun t => FL t + FH t := by
      funext t
      rw [hF, hFL, hFH, ← endPart_add (hf.low σ).toBd (hf.high σ).toBd]
      congr 1; funext s; exact low_add_high σ f s
    have hsub : {t | ENNReal.ofReal σ < G t} ∩ Set.Ioc 0 1 ⊆ {t | 2 * (c₀ * ENNReal.ofReal σ) < sharp M FH t} := by
      rintro t ⟨ht, ht01⟩
      rw [Set.mem_ofPred_eq, hG, ENNReal.lt_div_iff_mul_lt (Or.inl h3c) (Or.inl h3t)] at ht
      obtain ⟨k, hk, h1⟩ := lt_sharp_iff.1 ht
      refine lt_sharp_iff.2 ⟨k, hk, ?_⟩
      have h2 : osc k F t ≤ c₀ * ENNReal.ofReal σ + osc k FH t := by
        rw [hFHL]
        refine (osc_add_le (bd_endPart _ _ _ _) (bd_endPart _ _ _ _) k t).trans (add_le_add ?_ le_rfl)
        exact h.osc_endPart_le hp he c hl (hf.low σ).toBd (enorm_low_le f) k ht01
      by_contra hcon
      refine absurd (h1.trans_le (h2.trans (add_le_add le_rfl (not_lt.1 hcon)))) (not_lt.2 (le_of_eq ?_))
      ring
    have h3 : circ {t | ENNReal.ofReal σ < G t} ≤ circ {t | 2 * (c₀ * ENNReal.ofReal σ) < sharp M FH t} := by
      have h4 : MeasurableSet {t | ENNReal.ofReal σ < G t} := measurableSet_lt measurable_const hGm
      have h5 : circ {t | ENNReal.ofReal σ < G t} = circ ({t | ENNReal.ofReal σ < G t} ∩ Set.Ioc 0 1) := by
        rw [circ, Measure.restrict_apply h4, Measure.restrict_apply (h4.inter measurableSet_Ioc),
          Set.inter_assoc, Set.inter_self]
      rw [h5]; exact measure_mono hsub
    have h6 := weak_sharp hp M (bd_endPart e c l (high σ f)) (c₀ * ENNReal.ofReal σ)
    have h7 : ∫⁻ t, ‖FH t‖ₑ ^ p ∂circ ≤ ∫⁻ t, ‖part (Ico a (a + l)) (high σ f) t‖ₑ ^ p ∂circ := by
      rw [← circleNorm_rpow hp0 (bd_endPart _ _ _ _).meas, ← circleNorm_rpow hp0 (bd_part _ _).meas]
      exact ENNReal.rpow_le_rpow (circleNorm_endPart_le hp a hl (high σ f) hec) hp0.le
    have hσp : ENNReal.ofReal σ ^ p ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hσ0]
    have hσpt : ENNReal.ofReal σ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
    have h8 : circ {t | ENNReal.ofReal σ < G t} ≤ (ENNReal.ofReal σ ^ p)⁻¹ *
        ∫⁻ t, ‖part (Ico a (a + l)) (high σ f) t‖ₑ ^ p ∂circ := by
      rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hσp) (Or.inl hσpt), mul_comm]
      calc _ ≤ (c₀ * ENNReal.ofReal σ) ^ p * circ {t | 2 * (c₀ * ENNReal.ofReal σ) < sharp M FH t} := by
            gcongr
            exact le_mul_of_one_le_left' hc₀1
        _ ≤ _ := h6.trans h7
    calc _ ≤ ENNReal.ofReal (σ ^ (r - 1)) * ((ENNReal.ofReal σ ^ p)⁻¹ *
          ∫⁻ t, ‖part (Ico a (a + l)) (high σ f) t‖ₑ ^ p ∂circ) := by gcongr
      _ = _ := by
          rw [← mul_assoc]
          congr 1
          rw [ENNReal.ofReal_rpow_of_pos hσ0, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_neg hσ0.le, ← Real.rpow_add hσ0]
          congr 2; ring
  have h9 := fefferman_stein hr0 hFB (continuous_endPart e c l f) hsharp
  set m := ∫ u, F u ∂circ with hm
  have h10 : circleNorm r (fun t => F t - m) ≤ K₀ ^ (1 / r) * γ ^ (1 / r) := by
    rw [circleNorm_le_iff hr0 (hFB.sub (bd_const m)).meas, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one, hK₀, mul_assoc]
    exact h9
  have h11 : circleNorm r (fun _ : ℝ => m) ≤ ‖coef f c‖ₑ :=
    (circleNorm_le_bound hr0 stronglyMeasurable_const fun _ => le_rfl).trans (integral_endPart e c he hl f)
  have h12 : F = fun t => (F t - m) + m := by funext t; abel
  rw [h12]
  exact (circleNorm_add_le hr1 (hFB.sub (bd_const m)).meas stronglyMeasurable_const).trans (add_le_add h10 h11)

/-! ### The extrapolation theorem -/

/-- The exponent `θ = min (p / r) (p' / r')`, where `p' = p / (p - 1)` and `r' = r / (r - 1)`. -/
noncomputable def theta (p r : ℝ) : ℝ := min (p / r) (p / (p - 1) / (r / (r - 1)))

theorem theta_pos {p r : ℝ} (hp : 1 < p) (hr : 1 < r) : 0 < theta p r := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < r - 1 := by linarith
  exact lt_min (by positivity) (by positivity)

theorem theta_of_le {p r : ℝ} (hp : 1 < p) (h : p ≤ r) : theta p r = p / r := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < r - 1 := by linarith
  have h3 : 0 < r := by linarith
  refine min_eq_left ?_
  rw [div_div_div_eq, div_le_div_iff₀ h3 (by positivity)]
  have : 0 ≤ p * (r * (r - p)) := by have := sub_nonneg.2 h; positivity
  nlinarith

theorem theta_of_ge {p r : ℝ} (hr : 1 < r) (h : r ≤ p) : theta p r = p / (r * ((p - 1) / (r - 1))) := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < r - 1 := by linarith
  have h3 : 0 < r := by linarith
  have e : p / (p - 1) / (r / (r - 1)) = p / (r * ((p - 1) / (r - 1))) := by field_simp
  rw [theta, e, min_eq_right]
  refine div_le_div_of_nonneg_left (by linarith) h3 ?_
  refine le_mul_of_one_le_right h3.le ?_
  rw [le_div_iff₀ h2]; linarith

theorem theta_le_one {p r : ℝ} (hp : 1 < p) (hr : 1 < r) : theta p r ≤ 1 := by
  rcases le_total p r with h | h
  · rw [theta_of_le hp h, div_le_one (by linarith)]; exact h
  · refine (min_le_right _ _).trans ?_
    have h1 : 0 < p - 1 := by linarith
    have h2 : 0 < r - 1 := by linarith
    rw [div_div_div_eq, div_le_one (by positivity)]
    nlinarith

theorem div_ofReal_div {q : ℝ≥0∞} {p s : ℝ} (_hp : 0 < p) (hs : 0 < s) :
    q / ENNReal.ofReal (p / s) = q / ENNReal.ofReal p * ENNReal.ofReal s := by
  rw [ENNReal.ofReal_div_of_pos hs, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl (ENNReal.inv_ne_top.2 (by simpa using hs)) |>.imp id id),
    inv_inv]
  ring

variable {q : ℝ≥0∞} {p r : ℝ} {L : ℝ≥0}

theorem LowerFin.singleBound (h : LowerFin X q p L) (hq : q ≠ 0) (hp : 1 < p) : SingleBound X p (3 * L) :=
  fun a b _ hf => h.bounded_single hp hq a b hf

/-- The coefficients at chosen points of the intervals. -/
theorem LowerFin.points (h : LowerFin X q p L) (_hq : q ≠ 0) (hp : 1 < p) {n : ℕ} {a b : Fin n → ℤ}
    (hd : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) (c : Fin n → ℤ)
    (hc : ∀ i, a i < b i → c i ∈ Ico (a i) (b i)) {f : ℝ → X} (hf : Bd f) :
    seqNorm q (fun i => if a i < b i then ‖coef f (c i)‖ₑ else 0) ≤ 3 * L * circleNorm p f := by
  have hp0 : 0 < p := by linarith
  have h1 := h.bounded hp (N := n) (a := fun i => if a i < b i then c i else 0)
    (b := fun i => if a i < b i then c i + 1 else 0) ?_ hf
  · refine le_trans (le_of_eq ?_) h1
    congr 1; funext i
    split_ifs with hi
    · have h2 : Ico (c i) (c i + 1) = {c i} := by ext m; simp only [mem_Ico, mem_singleton]; omega
      rw [h2]
      have h3 : circleNorm p (part {c i} f) = circleNorm p (fun _ : ℝ => coef f (c i)) :=
        circleNorm_congr hp0 (bd_part _ _).meas stronglyMeasurable_const fun t => by
          rw [part, trigPoly, sum_singleton, norm_smul, norm_expi, one_mul]
      rw [h3, circleNorm, eLpNorm_const _ (by simpa using hp0) (IsProbabilityMeasure.ne_zero circ)]
      simp
    · have : part (Ico (0 : ℤ) 0) f = 0 := by funext t; simp [part, trigPoly]
      rw [this, circleNorm_zero]
  · intro i j hij
    have := hd i j hij
    by_cases hi : a i < b i
    · by_cases hj : a j < b j
      · simp only [hi, hj, if_true]
        have h4 : c i ≠ c j := fun h5 => Finset.disjoint_left.1 this (hc i hi) (h5 ▸ hc j hj)
        refine Finset.disjoint_left.2 fun m h6 h7 => h4 ?_
        rw [mem_Ico] at h6 h7; omega
      · simp [hj]
    · simp [hi]

/-- The extrapolated estimate for step functions. -/
theorem LowerFin.extrapolate_step (h : LowerFin X q p L) (hpq : ENNReal.ofReal p ≤ q) (hp : 1 < p) (hr : 1 < r) :
    ∃ K : ℝ≥0, ∀ (n : ℕ) (a b : Fin n → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
      ∀ (M : ℕ) (f : ℝ → X), Step M f →
        seqNorm (q / ENNReal.ofReal (theta p r)) (fun i => circleNorm r (part (Ico (a i) (b i)) f)) ≤
          K * circleNorm r f := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have hq0 : q ≠ 0 := fun h0 => hp' (le_antisymm (h0 ▸ hpq) zero_le)
  have hq1 : 1 ≤ q / ENNReal.ofReal p := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp') (Or.inl ENNReal.ofReal_ne_top), one_mul]; exact hpq
  have hq2 : q / ENNReal.ofReal p ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  have hL : (3 * L : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hLp : (3 * L : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hL
  have hsb := h.singleBound hq0 hp
  have hAt : ∀ {M : ℕ} {f : ℝ → X}, Step M f → ∫⁻ t, ‖f t‖ₑ ^ r ∂circ ≠ ⊤ := fun {M f} hf => by
    rw [← circleNorm_rpow hr0 hf.meas]
    exact ENNReal.rpow_ne_top_of_nonneg hr0.le (hf.toBd.circleNorm_ne_top hr0)
  rcases lt_trichotomy r p with hrp | rfl | hpr
  · -- `r < p`
    obtain ⟨K, hK, hK1⟩ := hsb.low_branch hr hrp hL
    set κ := (p - 1) / (r - 1) with hκ
    have hκ1 : 1 < κ := by rw [hκ, lt_div_iff₀ (by linarith)]; linarith
    have hκ0 : 0 < κ := by linarith
    have hrκ : 0 < r * κ := by positivity
    have hpr : (0 : ℝ) < p - r := by linarith
    set K₂ := K * ((3 * L) ^ p * ENNReal.ofReal (p - r)⁻¹) with hK₂
    have hK₂t : K₂ ≠ ⊤ := ENNReal.mul_ne_top hK (ENNReal.mul_ne_top hLp ENNReal.ofReal_ne_top)
    have hK₃ : K₂ ^ (1 / (r * κ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂t
    refine ⟨(K₂ ^ (1 / (r * κ))).toNNReal, fun n a b hd M f hf => ?_⟩
    rw [ENNReal.coe_toNNReal hK₃, theta_of_ge hr hrp.le, ← hκ, div_ofReal_div hp0 hrκ,
      ← ENNReal.rpow_le_rpow_iff hrκ, ← seqNorm_rpow hq2 hrκ]
    set A := ∫⁻ t, ‖f t‖ₑ ^ r ∂circ with hA
    have hAt' : A ≠ ⊤ := hAt hf
    have hv : ∀ σ : ℝ, circleNorm p (low σ f) ^ p = ∫⁻ t, ‖low σ f t‖ₑ ^ p ∂circ := fun σ =>
      circleNorm_rpow hp0 (hf.low σ).meas
    have hβ := seqNorm_layers_le (w := fun σ => ENNReal.ofReal (σ ^ (r - p - 1)))
      (v := fun σ => circleNorm p (low σ f)) (u := fun (i : Fin n) σ => circleNorm p (part (Ico (a i) (b i)) (low σ f)))
      hp0 hpq hL (fun σ => h.bounded hp hd (hf.low σ).toBd) (by
        simp only [hv]
        rw [lintegral_low hr0 hrp hf.toBd]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt')
    simp only [hv] at hβ
    rw [lintegral_low hr0 hrp hf.toBd, ← hA] at hβ
    calc seqNorm (q / ENNReal.ofReal p) (fun i => circleNorm r (part (Ico (a i) (b i)) f) ^ (r * κ))
        ≤ seqNorm (q / ENNReal.ofReal p) (fun i => K * A ^ (κ - 1) * ∫⁻ σ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (σ ^ (r - p - 1)) * circleNorm p (part (Ico (a i) (b i)) (low σ f)) ^ p) := by
          refine seqNorm_mono fun i => ?_
          rw [ENNReal.rpow_mul, circleNorm_rpow hr0 (bd_part _ _).meas]
          simp only [circleNorm_rpow hp0 (bd_part _ _).meas]
          exact hK1 (a i) (b i) M f hf
      _ ≤ K * A ^ (κ - 1) * ((3 * L) ^ p * (ENNReal.ofReal (p - r)⁻¹ * A)) := by
          rw [seqNorm_const_mul hq2]
          gcongr
      _ = K₂ * (A ^ (κ - 1) * A) := by rw [hK₂]; ring
      _ = K₂ * A ^ κ := by
          congr 1
          nth_rewrite 2 [← ENNReal.rpow_one A]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, sub_add_cancel]
      _ = (K₂ ^ (1 / (r * κ)) * circleNorm r f) ^ (r * κ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hrκ.le, ← ENNReal.rpow_mul, one_div_mul_cancel hrκ.ne',
            ENNReal.rpow_one, ENNReal.rpow_mul, circleNorm_rpow hr0 hf.meas]
  · -- `r = p`
    refine ⟨3 * L, fun n a b hd M f hf => ?_⟩
    rw [theta_of_le hp le_rfl, div_self hp0.ne', ENNReal.ofReal_one, div_one]
    exact_mod_cast h.bounded hp hd hf.toBd
  · -- `p < r`
    obtain ⟨K, hK, hK1⟩ := hsb.high_branch hp hpr hL
    have hrp : (0 : ℝ) < r - p := by linarith
    set s := q / ENNReal.ofReal (theta p r) with hs
    have hsq : s = q / ENNReal.ofReal p * ENNReal.ofReal r := by
      rw [hs, theta_of_le hp hpr.le, div_ofReal_div hp0 hr0]
    have hqs : q ≤ s := by
      rw [hs, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using theta_pos hp hr)) (Or.inl ENNReal.ofReal_ne_top)]
      calc q * ENNReal.ofReal (theta p r) ≤ q * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.2 (theta_le_one hp hr)
        _ = q := mul_one q
    have hs1 : 1 ≤ s := (ENNReal.one_le_ofReal.2 hp.le).trans (hpq.trans hqs)
    have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs1).ne'
    set K₂ := (3 * L : ℝ≥0∞) ^ p * ENNReal.ofReal (r - p)⁻¹ with hK₂
    have hK₂t : K₂ ≠ ⊤ := ENNReal.mul_ne_top hLp ENNReal.ofReal_ne_top
    set K₃ := 2 * K * K₂ ^ (1 / r) + (3 * L + 3 * L) with hK₃
    have hK₃t : K₃ ≠ ⊤ := by
      have : K₂ ^ (1 / r) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK₂t
      finiteness
    refine ⟨K₃.toNNReal, fun n a b hd M f hf => ?_⟩
    rw [ENNReal.coe_toNNReal hK₃t]
    set A := ∫⁻ t, ‖f t‖ₑ ^ r ∂circ with hA
    have hAt' : A ≠ ⊤ := hAt hf
    have hv : ∀ σ : ℝ, circleNorm p (high σ f) ^ p = ∫⁻ t, ‖high σ f t‖ₑ ^ p ∂circ := fun σ =>
      circleNorm_rpow hp0 (hf.high σ).meas
    set γ : Fin n → ℝ≥0∞ := fun i => ∫⁻ σ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (σ ^ (r - p - 1)) * circleNorm p (part (Ico (a i) (b i)) (high σ f)) ^ p with hγ
    have hγ1 : seqNorm (q / ENNReal.ofReal p) γ ≤ K₂ * A := by
      have := seqNorm_layers_le (w := fun σ => ENNReal.ofReal (σ ^ (r - p - 1)))
        (v := fun σ => circleNorm p (high σ f)) (u := fun (i : Fin n) σ => circleNorm p (part (Ico (a i) (b i)) (high σ f)))
        hp0 hpq hL (fun σ => h.bounded hp hd (hf.high σ).toBd) (by
          simp only [hv]
          rw [lintegral_high hp0 hpr hf.toBd]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAt')
      simp only [hv] at this
      rw [lintegral_high hp0 hpr hf.toBd, ← hA, ← mul_assoc] at this
      exact this
    have hγ2 : seqNorm s (fun i => γ i ^ (1 / r)) ≤ K₂ ^ (1 / r) * circleNorm r f := by
      rw [← ENNReal.rpow_le_rpow_iff hr0, hsq, ← seqNorm_rpow hq2 hr0]
      simp only [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one,
        circleNorm_rpow hr0 hf.meas]
      exact hγ1
    have hpt : ∀ c : Fin n → ℤ, (∀ i, a i < b i → c i ∈ Ico (a i) (b i)) →
        seqNorm s (fun i => if a i < b i then ‖coef f (c i)‖ₑ else 0) ≤ 3 * L * circleNorm r f := fun c hc =>
      (seqNorm_antitone hq0 hqs _).trans ((h.points hq0 hp hd c hc hf.toBd).trans
        (mul_le_mul_right (circleNorm_mono_exponent hpr.le hf.meas) _))
    have hone : ∀ i, circleNorm r (part (Ico (a i) (b i)) f) ≤ 2 * K * γ i ^ (1 / r) +
        ((if a i < b i then ‖coef f (a i)‖ₑ else 0) + if a i < b i then ‖coef f (b i - 1)‖ₑ else 0) := by
      intro i
      by_cases hi : a i < b i
      · obtain ⟨l, hl⟩ : ∃ l : ℕ, b i = a i + l := ⟨(b i - a i).toNat, by omega⟩
        have hl0 : 0 < l := by omega
        simp only [hi, if_true]
        have e1 : part (Ico (a i) (b i)) f = fun t => expi (a i * t) • endPart 1 (a i) l f t +
            expi ((a i + l - 1 : ℤ) * t) • endPart (-1) (a i + l - 1) l f t := by
          funext t; rw [hl]; exact part_eq_ends (a i) hl0 f t
        have h1 := hK1 (a i) l hl0 1 (a i) (Or.inl ⟨rfl, rfl⟩) M f hf
        have h2 := hK1 (a i) l hl0 (-1) (a i + l - 1) (Or.inr ⟨rfl, rfl⟩) M f hf
        simp only [← circleNorm_rpow hp0 (bd_part _ _).meas, ← hl] at h1 h2
        rw [e1]
        refine (circleNorm_add_le hr.le ((bd_endPart _ _ _ _).expi_smul _).meas
          ((bd_endPart _ _ _ _).expi_smul _).meas).trans ?_
        rw [circleNorm_expi_smul hr0 (bd_endPart _ _ _ _), circleNorm_expi_smul hr0 (bd_endPart _ _ _ _), ← hl]
        refine (add_le_add h1 h2).trans (le_of_eq ?_)
        simp only [hγ]; ring
      · have : part (Ico (a i) (b i)) f = 0 := by funext t; simp [part, trigPoly, Ico_eq_empty hi]
        rw [this, circleNorm_zero]; exact zero_le
    calc seqNorm s (fun i => circleNorm r (part (Ico (a i) (b i)) f))
        ≤ seqNorm s (fun i => 2 * K * γ i ^ (1 / r)) +
          (seqNorm s (fun i => if a i < b i then ‖coef f (a i)‖ₑ else 0) +
            seqNorm s (fun i => if a i < b i then ‖coef f (b i - 1)‖ₑ else 0)) :=
          (seqNorm_mono hone).trans ((seqNorm_add_le hs1 _ _).trans (add_le_add le_rfl (seqNorm_add_le hs1 _ _)))
      _ ≤ 2 * K * (K₂ ^ (1 / r) * circleNorm r f) + (3 * L * circleNorm r f + 3 * L * circleNorm r f) := by
          rw [seqNorm_const_mul hs0]
          gcongr
          · exact hpt a fun i hi => by rw [mem_Ico]; omega
          · exact hpt (fun i => b i - 1) fun i hi => by rw [mem_Ico]; omega
      _ = K₃ * circleNorm r f := by rw [hK₃]; ring

/-! ### From step functions to trigonometric polynomials -/

omit [CompleteSpace X] in
/-- Uniform approximation of a trigonometric polynomial by dyadic step functions. -/
theorem exists_step_near (S : Finset ℤ) (c : ℤ → X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (f : ℝ → X), Step M f ∧ ∀ t, ‖trigPoly S c t - f t‖ ≤ ε := by
  set K : ℝ := ∑ n ∈ S, 2 * π * |(n : ℝ)| * ‖c n‖ with hK
  have hK0 : 0 ≤ K := sum_nonneg fun n _ => by positivity
  have hlip : ∀ s t, ‖trigPoly S c s - trigPoly S c t‖ ≤ K * |t - s| := by
    intro s t
    rw [trigPoly, trigPoly, ← sum_sub_distrib, hK, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    rw [← sub_smul, norm_smul, norm_expi_sub_expi, ← mul_sub]
    have := norm_one_sub_expi_le (n * (t - s))
    rw [abs_mul] at this
    calc _ ≤ 2 * π * (|(n : ℝ)| * |t - s|) * ‖c n‖ := by gcongr
      _ = _ := by ring
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (K + 1) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  have h0 : (0 : ℝ) < 2 ^ M := by positivity
  refine ⟨M, fun t => trigPoly S c (idx M t / 2 ^ M), ⟨⟨?_, ?_⟩, fun s t h => by simp only [h]⟩, fun t => ?_⟩
  · exact (StronglyMeasurable.of_discrete (f := fun j : ℤ => trigPoly S c (j / 2 ^ M))).comp_measurable
      (measurable_idx M)
  · exact ⟨_, fun t => norm_trigPoly_le S c _⟩
  · refine (hlip _ _).trans ?_
    have h1 := mem_cell_idx M t
    rw [cell, Set.mem_Ioc] at h1
    have e : (1 / 2 : ℝ) ^ M = 1 / 2 ^ M := by rw [div_pow, one_pow]
    have h2 : |(idx M t : ℝ) / 2 ^ M - t| ≤ (1 / 2) ^ M := by
      rw [sub_div] at h1
      rw [e, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    calc K * |(idx M t : ℝ) / 2 ^ M - t| ≤ (K + 1) * (ε / (K + 1)) := by
          gcongr
          · linarith
          · exact h2.trans hM.le
      _ = ε := by field_simp

/-- The extrapolated estimate for finite families of intervals. -/
theorem LowerFin.extrapolate (h : LowerFin X q p L) (hpq : ENNReal.ofReal p ≤ q) (hp : 1 < p) (hr : 1 < r) :
    ∃ K : ℝ≥0, LowerFin X (q / ENNReal.ofReal (theta p r)) r K := by
  have hr0 : 0 < r := by linarith
  obtain ⟨K, hK⟩ := h.extrapolate_step hpq hp hr
  refine ⟨K, fun n a b hd S c => ?_⟩
  set s := q / ENNReal.ofReal (theta p r) with hs
  have hqs : q ≤ s := by
    rw [hs, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using theta_pos hp hr)) (Or.inl ENNReal.ofReal_ne_top)]
    calc q * ENNReal.ofReal (theta p r) ≤ q * 1 := by
          gcongr; exact ENNReal.ofReal_le_one.2 (theta_le_one hp hr)
      _ = q := mul_one q
  have hs1 : 1 ≤ s := (ENNReal.one_le_ofReal.2 hp.le).trans (hpq.trans hqs)
  have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs1).ne'
  set Z : ℝ≥0∞ := seqNorm s fun i => (#(Ico (a i) (b i)) : ℝ≥0∞) with hZ
  have hZt : Z ≠ ⊤ := seqNorm_ne_top fun i => ENNReal.natCast_ne_top _
  set F := trigPoly S c with hF
  have hFB : Bd F := bd_trigPoly S c
  have key : ∀ ε : ℝ, 0 < ε → seqNorm s (fun i => circleNorm r (trigPoly (S ∩ Ico (a i) (b i)) c)) ≤
      K * circleNorm r F + ENNReal.ofReal ε * (K + Z) := by
    intro ε hε
    obtain ⟨M, f, hf, hfε⟩ := exists_step_near S c hε
    have hg : Bd fun t => F t - f t := hFB.sub hf.toBd
    have hgε : ∀ t, ‖F t - f t‖ₑ ≤ ENNReal.ofReal ε := fun t => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfε t)
    have h1 : ∀ i, circleNorm r (trigPoly (S ∩ Ico (a i) (b i)) c) ≤
        circleNorm r (part (Ico (a i) (b i)) f) + ENNReal.ofReal ε * #(Ico (a i) (b i)) := by
      intro i
      have h2 : trigPoly (S ∩ Ico (a i) (b i)) c = fun t => part (Ico (a i) (b i)) f t +
          part (Ico (a i) (b i)) (fun t => F t - f t) t := by
        funext t
        rw [← part_trigPoly, ← part_add hf.toBd hg]
        congr 1; funext u; simp [hF]
      rw [h2]
      refine (circleNorm_add_le hr.le (bd_part _ _).meas (bd_part _ _).meas).trans (add_le_add le_rfl ?_)
      refine circleNorm_le_bound hr0 (bd_part _ _).meas fun t => ?_
      rw [part, trigPoly]
      refine (eNorm_sum_le _ _).trans ?_
      rw [mul_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun m _ => ?_
      rw [eNorm_smul, ← ofReal_norm (expi _), norm_expi, ENNReal.ofReal_one, one_mul]
      refine (norm_coef_le m).trans ((lintegral_mono hgε).trans (by simp))
    have h3 : circleNorm r f ≤ circleNorm r F + ENNReal.ofReal ε := by
      have h4 : f = fun t => F t + (-1 : ℂ) • (F t - f t) := by funext t; simp
      have h5 : circleNorm r (fun t => (-1 : ℂ) • (F t - f t)) ≤ ENNReal.ofReal ε :=
        circleNorm_le_bound hr0 (hg.const_smul _).meas fun t => by
          rw [← ofReal_norm, norm_smul, norm_neg, norm_one, one_mul, ofReal_norm]; exact hgε t
      rw [h4]
      exact (circleNorm_add_le hr.le hFB.meas (hg.const_smul _).meas).trans (add_le_add le_rfl h5)
    calc _ ≤ seqNorm s (fun i => circleNorm r (part (Ico (a i) (b i)) f)) +
          seqNorm s (fun i => ENNReal.ofReal ε * (#(Ico (a i) (b i)) : ℝ≥0∞)) :=
          (seqNorm_mono h1).trans (seqNorm_add_le hs1 _ _)
      _ ≤ K * (circleNorm r F + ENNReal.ofReal ε) + ENNReal.ofReal ε * Z := by
          rw [seqNorm_const_mul hs0]
          gcongr
          exact (hK n a b hd M f hf).trans (by gcongr)
      _ = _ := by ring
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hKZ : (K + Z : ℝ≥0∞) ≠ ⊤ := by finiteness
  set D := (K + Z : ℝ≥0∞).toReal + 1 with hD
  have hD0 : 0 < D := by have : 0 ≤ (K + Z : ℝ≥0∞).toReal := ENNReal.toReal_nonneg; linarith
  refine (key (ε / D) (by positivity)).trans (add_le_add le_rfl ?_)
  calc ENNReal.ofReal (ε / D) * (K + Z : ℝ≥0∞) = ENNReal.ofReal (ε / D * (K + Z : ℝ≥0∞).toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hKZ]
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hD0]
        exact mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg ε)
    _ = ε := ENNReal.ofReal_coe_nnreal

/-- **Endpoint extrapolation of lower decompositions.**  Let `1 < p, r < ∞`, `1 ≤ q ≤ ∞` and
`θ = min (p / r) (p' / r')`.  A Banach space with lower `ℓ^q (L^p)` decompositions has lower
`ℓ^{q/θ} (L^r)` decompositions. -/
theorem HasLower.extrapolate (h : HasLower X q p) (hq : 1 ≤ q) (hp : 1 < p) (hr : 1 < r) :
    HasLower X (q / ENNReal.ofReal (theta p r)) r := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hs0 : q / ENNReal.ofReal (theta p r) ≠ 0 := by
    simp only [ne_eq, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hq0, ENNReal.ofReal_ne_top⟩
  obtain ⟨L, hL⟩ := h
  rw [lowerPartition_iff_lowerFin hq0] at hL
  rcases subsingleton_or_nontrivial X with hX | hX
  · refine ⟨0, (lowerPartition_iff_lowerFin hs0).2 fun N a b _ S c => ?_⟩
    have h1 : ∀ f : ℝ → X, circleNorm r f = 0 := fun f => by
      rw [show f = 0 from Subsingleton.elim _ _, circleNorm_zero]
    simp only [h1, seqNorm_zero hs0, mul_zero, le_refl]
  · obtain ⟨K, hK⟩ := hL.extrapolate (hL.exponent_ge hq0 (by linarith)) hp hr
    exact ⟨K, (lowerPartition_iff_lowerFin hs0).2 hK⟩

/-- Lower decompositions contain the boundedness of the Riesz projection. -/
theorem HasLower.rieszBounded (h : HasLower X q p) (hq : q ≠ 0) : RieszBounded X p := by
  obtain ⟨L, hL⟩ := h
  exact ((lowerPartition_iff_lowerFin hq).1 hL).rieszBounded hq

/-- The boundedness of the Riesz projection is the lower `ℓ^∞ (L^p)` decomposition. -/
theorem hasLower_top_iff (hp : 1 ≤ p) : HasLower X ⊤ p ↔ RieszBounded X p := by
  refine ⟨fun h => h.rieszBounded ENNReal.top_ne_zero, fun h => ?_⟩
  obtain ⟨L, hL⟩ := h.lowerFin hp
  exact ⟨L, (lowerPartition_iff_lowerFin ENNReal.top_ne_zero).2 hL⟩

/-- **Independence of the exponent**: if the Riesz projection is bounded on `L^p(X)` for one exponent
`1 < p < ∞`, then it is bounded on `L^r(X)` for all `1 < r < ∞`. -/
theorem RieszBounded.exponent (h : RieszBounded X p) (hp : 1 < p) (hr : 1 < r) : RieszBounded X r := by
  have h1 := ((hasLower_top_iff hp.le).2 h).extrapolate le_top hp hr
  exact h1.rieszBounded (by simp [ENNReal.div_eq_zero_iff])

end vector

end IntervalDecompositionExtrapolation
