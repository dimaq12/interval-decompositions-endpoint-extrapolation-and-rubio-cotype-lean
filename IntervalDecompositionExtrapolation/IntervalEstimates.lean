import IntervalDecompositionExtrapolation.Decompositions

/-!
# Uniform estimates for single intervals

Weak type `(1, 1)` estimates for the projections onto intervals, uniform in the interval, and the
decomposition of such a projection into two one-sided parts which map bounded functions to functions of
bounded mean oscillation.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Dyadic step functions and truncations -/

section step
variable {X : Type*} [NormedAddCommGroup X]

/-- Bounded functions that are constant on the dyadic intervals of level `N`. -/
structure Step (N : ℕ) (f : ℝ → X) : Prop extends Bd f where
  const : ∀ s t, idx N s = idx N t → f s = f t

theorem Step.dmean {N : ℕ} {f : ℝ → X} (hf : Step N f) (t : ℝ) : dmean N (fun s => ‖f s‖ₑ) t = ‖f t‖ₑ := by
  have h1 : ∀ s ∈ cell N (idx N t), ‖f s‖ₑ = ‖f t‖ₑ := fun s hs => by rw [hf.const s t (mem_cell.1 hs)]
  rw [IntervalDecompositionExtrapolation.dmean, setLIntegral_congr_fun (measurableSet_cell _ _) h1,
    ← IntervalDecompositionExtrapolation.dmean, dmean_const]

/-- The part of a function where the norm is at most `σ`. -/
noncomputable def low (σ : ℝ) (f : ℝ → X) : ℝ → X := {t | ‖f t‖ ≤ σ}.indicator f

/-- The part of a function where the norm exceeds `σ`. -/
noncomputable def high (σ : ℝ) (f : ℝ → X) : ℝ → X := {t | σ < ‖f t‖}.indicator f

theorem low_add_high (σ : ℝ) (f : ℝ → X) (t : ℝ) : f t = low σ f t + high σ f t := by
  by_cases h : ‖f t‖ ≤ σ
  · simp [low, high, h, not_lt.2 h]
  · simp [low, high, h, not_le.1 h]

theorem Step.low {N : ℕ} {f : ℝ → X} (hf : Step N f) (σ : ℝ) : Step N (low σ f) where
  toBd := hf.toBd.indicator (measurableSet_le hf.meas.norm.measurable measurable_const)
  const := fun s t h => by simp only [IntervalDecompositionExtrapolation.low, Set.indicator, Set.mem_ofPred_eq, hf.const s t h]

theorem Step.high {N : ℕ} {f : ℝ → X} (hf : Step N f) (σ : ℝ) : Step N (high σ f) where
  toBd := hf.toBd.indicator (measurableSet_lt measurable_const hf.meas.norm.measurable)
  const := fun s t h => by simp only [IntervalDecompositionExtrapolation.high, Set.indicator, Set.mem_ofPred_eq, hf.const s t h]

theorem enorm_low_le {σ : ℝ} (f : ℝ → X) (t : ℝ) : ‖low σ f t‖ₑ ≤ ENNReal.ofReal σ := by
  by_cases h : ‖f t‖ ≤ σ
  · rw [low, Set.indicator_of_mem (by exact h), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  · simp [low, h]

theorem enorm_low_rpow {p : ℝ} (hp : 0 < p) (σ : ℝ) (f : ℝ → X) (t : ℝ) :
    ‖low σ f t‖ₑ ^ p = {t | ‖f t‖ ≤ σ}.indicator (fun t => ‖f t‖ₑ ^ p) t := by
  by_cases h : ‖f t‖ ≤ σ <;> simp [low, h, ENNReal.zero_rpow_of_pos hp]

theorem enorm_high_rpow {p : ℝ} (hp : 0 < p) (σ : ℝ) (f : ℝ → X) (t : ℝ) :
    ‖high σ f t‖ₑ ^ p = {t | σ < ‖f t‖}.indicator (fun t => ‖f t‖ₑ ^ p) t := by
  by_cases h : σ < ‖f t‖ <;> simp [high, h, ENNReal.zero_rpow_of_pos hp]

/-- Splitting a power of the norm. -/
theorem ofReal_norm_rpow_mul {x : X} {a p : ℝ} (ha : 0 < a) (hp : 0 < p) (c : ℝ) (hc : 0 < c) :
    ENNReal.ofReal (‖x‖ ^ a / c) * ‖x‖ₑ ^ p = ENNReal.ofReal c⁻¹ * ‖x‖ₑ ^ (a + p) := by
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le,
    ofReal_norm, mul_assoc, ENNReal.rpow_add_of_nonneg _ _ ha.le hp.le]

/-- `∫ σ ^ (r - 1 - p) ‖f^σ‖_p ^ p dσ = ‖f‖_r ^ r / (r - p)` for the upper truncations, `p < r`. -/
theorem lintegral_high {r p : ℝ} (hp : 0 < p) (hr : p < r) {f : ℝ → X} (hf : Bd f) :
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) * ∫⁻ t, ‖high σ f t‖ₑ ^ p ∂circ =
      ENNReal.ofReal (r - p)⁻¹ * ∫⁻ t, ‖f t‖ₑ ^ r ∂circ := by
  simp only [enorm_high_rpow hp]
  rw [layer_high (sub_pos.2 hr) hf.meas.norm.measurable (fun t => norm_nonneg _) (hf.meas.eNorm.pow_const p),
    ← lintegral_const_mul _ (hf.meas.eNorm.pow_const r)]
  refine lintegral_congr fun t => ?_
  rw [ofReal_norm_rpow_mul (sub_pos.2 hr) hp _ (sub_pos.2 hr), sub_add_cancel]

/-- `∫ σ ^ (r - 1 - p) ‖f_σ‖_p ^ p dσ = ‖f‖_r ^ r / (p - r)` for the lower truncations, `r < p`. -/
theorem lintegral_low {r p : ℝ} (hr : 0 < r) (hp : r < p) {f : ℝ → X} (hf : Bd f) :
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - p - 1)) * ∫⁻ t, ‖low σ f t‖ₑ ^ p ∂circ =
      ENNReal.ofReal (p - r)⁻¹ * ∫⁻ t, ‖f t‖ₑ ^ r ∂circ := by
  have hp0 : 0 < p := hr.trans hp
  have hpr := sub_pos.2 hp
  have h1 := layer_low hpr hf.meas.norm.measurable (fun t => norm_nonneg _) (hf.meas.eNorm.pow_const p)
    (fun t ht => by rw [norm_eq_zero.1 ht, eNorm_zero, ENNReal.zero_rpow_of_pos hp0])
  simp only [enorm_low_rpow hp0]
  rw [show r - p - 1 = -(p - r) - 1 by ring, h1, ← lintegral_const_mul _ (hf.meas.eNorm.pow_const r)]
  refine lintegral_congr fun t => ?_
  rcases eq_or_ne (f t) 0 with h0 | h0
  · simp [h0, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos hr]
  · have h2 : 0 < ‖f t‖ := norm_pos_iff.2 h0
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos h2, ENNReal.ofReal_rpow_of_pos h2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_eq_inv_mul, mul_assoc, ← Real.rpow_add h2]
    congr 2; ring

end step

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Uniform boundedness of the projections onto intervals, for bounded functions. -/
def SingleBound (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (p : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ (a b : ℤ) (f : ℝ → X), Bd f → circleNorm p (part (Ico a b) f) ≤ C * circleNorm p f

theorem exists_abel_parameter (l : ℕ) (w : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∑ n ∈ range l, (1 - ρ ^ n) * w n < ε := by
  have hc : Continuous fun ρ : ℝ => ∑ n ∈ range l, (1 - ρ ^ n) * w n := by fun_prop
  have h1 : Filter.Tendsto (fun ρ : ℝ => ∑ n ∈ range l, (1 - ρ ^ n) * w n) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using this
  have h2 := h1.eventually_lt_const hε
  have h3 : ∀ᶠ ρ : ℝ in nhdsWithin 1 (Set.Iio 1), ρ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨ρ, h4, h5⟩ := (h2.and h3).exists
  exact ⟨ρ, h5.1.le, h5.2, h4⟩

theorem part_Ico_eq (a : ℤ) (l : ℕ) (f : ℝ → X) (t : ℝ) :
    part (Ico a (a + l)) f t = ∑ n ∈ range l, expi ((a + n : ℤ) * t) • coef f (a + n) := by
  rw [part, trigPoly]
  refine (sum_nbij' (fun n : ℕ => a + (n : ℤ)) (fun m => (m - a).toNat) ?_ ?_ ?_ ?_ ?_).symm
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro n _; simp
  · intro n hn; simp only [mem_Ico] at hn; omega
  · intro n _; rfl

variable [CompleteSpace X]

theorem SingleBound.abel {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (h : SingleBound X p C) {e : ℤ} (he : e = 1 ∨ e = -1)
    {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (f : ℝ → X) (hf : Bd f) :
    circleNorm p (conv (abel e ρ) f) ≤ C * circleNorm p f := by
  refine circleNorm_abel_le hp he h0 h1 hf fun K => ?_
  rcases he with rfl | rfl
  · refine le_trans (le_of_eq ?_) (h 0 (0 + K) f hf)
    congr 1; funext t
    rw [part_Ico_eq]
    simp
  · refine le_trans (le_of_eq ?_) (h (1 - K) (1 - K + K) f hf)
    congr 1; funext t
    rw [part_Ico_eq, ← sum_range_reflect]
    refine sum_congr rfl fun n hn => ?_
    have : (-1 : ℤ) * ((K - 1 - n : ℕ) : ℤ) = 1 - K + n := by
      have := mem_range.1 hn; omega
    rw [this]

/-- **Weak type `(1, 1)` for the projections onto intervals**, uniformly in the interval. -/
theorem SingleBound.weak {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (h : SingleBound X p C) (a b : ℤ) {N : ℕ} {f : ℝ → X}
    (hf : Step N f) (l : ℝ≥0∞) :
    l * circ {t | l < ‖part (Ico a b) f t‖ₑ} ≤ 8 * weakConst p C * ∫⁻ t, ‖f t‖ₑ ∂circ := by
  rcases le_or_gt b a with hab | hab
  · have : {t | l < ‖part (Ico a b) f t‖ₑ} = ∅ := by
      ext t; simp [part, trigPoly, Ico_eq_empty (not_lt.2 hab)]
    rw [this]; simp
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  rcases eq_or_ne l ⊤ with rfl | hlt
  · have : {t | (⊤ : ℝ≥0∞) < ‖part (Ico a (a + m)) f t‖ₑ} = ∅ := by ext t; simp
    rw [this]; simp
  have hl' : 0 < (l / 2).toReal := ENNReal.toReal_pos (by simp [hl0]) (ENNReal.div_ne_top hlt (by simp))
  obtain ⟨ρ, h0, h1, h2⟩ := exists_abel_parameter m (fun n => ‖coef f (a + n)‖) hl'
  set g : ℤ → ℝ → X := fun c t => expi (-(c * t)) • f t with hg
  have hgB : ∀ c, Bd (g c) := fun c => by
    have := hf.toBd.expi_smul (-c : ℝ)
    simpa only [neg_mul] using this
  have hgn : ∀ c t, ‖g c t‖ₑ = ‖f t‖ₑ := fun c t => by
    rw [← ofReal_norm, hg]; simp only; rw [norm_smul, norm_expi, one_mul, ofReal_norm]
  have hgN : ∀ c t, dmean N (fun s => ‖g c s‖ₑ) t = ‖g c t‖ₑ := fun c t => by
    simp only [hgn]; exact hf.dmean t
  have hcz := czKernel_abel (e := 1) (Or.inl rfl) h0 h1
  have hw : ∀ c, l / 4 * circ {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g c) t‖ₑ} ≤
      weakConst p C * ∫⁻ t, ‖f t‖ₑ ∂circ := fun c => by
    have := weak_type_conv hcz hp (h.abel hp (Or.inl rfl) h0 h1) (hgB c) (hgN c) (l / 4)
    simpa only [hgn] using this
  -- the regularised projection as a difference
  have hid : ∀ t, ∑ n ∈ range m, (ρ : ℂ) ^ n • (expi ((a + n : ℤ) * t) • coef f (a + n)) =
      expi (a * t) • conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g a) t -
        ((ρ : ℂ) ^ m * expi ((a + m : ℤ) * t)) • conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g (a + m)) t := by
    intro t
    have s1 := (hasSum_abel 1 h0 h1 (hgB a) t).const_smul (expi (a * t))
    have s2 := (hasSum_abel 1 h0 h1 (hgB (a + m)) t).const_smul ((ρ : ℂ) ^ m * expi ((a + m : ℤ) * t))
    have e1 : ∀ n : ℕ, expi (a * t) • ((ρ : ℂ) ^ n • (expi ((1 * n : ℤ) * t) • coef (g a) (1 * n))) =
        (ρ : ℂ) ^ n • (expi ((a + n : ℤ) * t) • coef f (a + n)) := by
      intro n
      rw [hg]; simp only
      rw [coef_expi_smul, smul_comm (expi _), smul_smul (expi _), ← expi_add, one_mul, add_comm (n : ℤ) a]
      congr 3; push_cast; ring
    have e2 : ∀ n : ℕ, ((ρ : ℂ) ^ m * expi ((a + m : ℤ) * t)) •
        ((ρ : ℂ) ^ n • (expi ((1 * n : ℤ) * t) • coef (g (a + m)) (1 * n))) =
        (ρ : ℂ) ^ (n + m) • (expi ((a + (n + m : ℕ) : ℤ) * t) • coef f (a + (n + m : ℕ))) := by
      intro n
      rw [hg]; simp only
      rw [coef_expi_smul, smul_smul, smul_smul, smul_smul, one_mul]
      have e3 : (n : ℤ) + (a + m) = a + (n + m : ℕ) := by push_cast; ring
      rw [e3]
      congr 1
      have e4 : expi ((a + (n + m : ℕ) : ℤ) * t) = expi ((a + m : ℤ) * t) * expi ((n : ℤ) * t) := by
        rw [← expi_add]; congr 1; push_cast; ring
      rw [e4, pow_add]; ring
    simp only [e1] at s1
    simp only [e2] at s2
    have s3 := s1.summable.sum_add_tsum_nat_add m
    rw [s1.tsum_eq, s2.tsum_eq] at s3
    rw [← s3, add_sub_cancel_right]
  have hsub : {t | l < ‖part (Ico a (a + m)) f t‖ₑ} ⊆
      {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g a) t‖ₑ} ∪
        {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g (a + m)) t‖ₑ} := by
    intro t ht
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    set D := ∑ n ∈ range m, (ρ : ℂ) ^ n • (expi ((a + n : ℤ) * t) • coef f (a + n)) with hD
    have h3 : ‖D‖ₑ ≤ l / 2 := by
      rw [hD, hid t]
      refine eNorm_sub_le.trans ?_
      rw [eNorm_smul, eNorm_smul]
      have n1 : ‖expi (a * t)‖ₑ = 1 := by rw [← ofReal_norm, norm_expi, ENNReal.ofReal_one]
      have n2 : ‖(ρ : ℂ) ^ m * expi ((a + m : ℤ) * t)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_mul, norm_expi, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
        exact ENNReal.ofReal_le_one.2 (pow_le_one₀ h0 h1.le)
      rw [n1, one_mul]
      refine (add_le_add hcon.1 (mul_le_of_le_one_left' n2 |>.trans hcon.2)).trans (le_of_eq ?_)
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ENNReal.div_eq_inv_mul]
    have h4 : ‖part (Ico a (a + m)) f t - D‖ₑ ≤ l / 2 := by
      rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top hlt (by simp) : l / 2 ≠ ⊤), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2.le)
      rw [part_Ico_eq, hD, ← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
      have e5 : expi ((a + n : ℤ) * t) • coef f (a + n) - (ρ : ℂ) ^ n • (expi ((a + n : ℤ) * t) • coef f (a + n)) =
          ((1 - ρ ^ n : ℝ) : ℂ) • (expi ((a + n : ℤ) * t) • coef f (a + n)) := by
        push_cast; rw [sub_smul, one_smul]
      rw [e5, norm_smul, norm_smul, norm_expi, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1.le))]
    have ht' : l < ‖part (Ico a (a + m)) f t‖ₑ := ht
    refine absurd ht' (not_lt.2 ?_)
    have : part (Ico a (a + m)) f t = D + (part (Ico a (a + m)) f t - D) := by abel
    rw [this, ← ENNReal.add_halves l]
    exact (eNorm_add_le _ _).trans (add_le_add h3 h4)
  have e6 : l = 4 * (l / 4) := (ENNReal.mul_div_cancel (by simp) (by simp)).symm
  calc l * circ {t | l < ‖part (Ico a (a + m)) f t‖ₑ}
      ≤ l * (circ {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g a) t‖ₑ} +
        circ {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g (a + m)) t‖ₑ}) := by
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ = 4 * (l / 4 * circ {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g a) t‖ₑ} +
        l / 4 * circ {t | l / 4 < ‖conv (IntervalDecompositionExtrapolation.abel 1 ρ) (g (a + m)) t‖ₑ}) := by
        nth_rewrite 1 [e6]; ring
    _ ≤ 4 * (weakConst p C * ∫⁻ t, ‖f t‖ₑ ∂circ + weakConst p C * ∫⁻ t, ‖f t‖ₑ ∂circ) :=
        mul_le_mul_right (add_le_add (hw a) (hw (a + m))) _
    _ = _ := by ring

/-! ### The two ends of an interval -/

/-- The coefficients `1 - (n + 1/2) / l`; those of `n` and `l - 1 - n` have sum one. -/
noncomputable def endCoef (l n : ℕ) : ℝ := 1 - (n + 1 / 2) / l

/-- One of the two ends of the projection of `f` onto an interval of length `l`: the frequencies are
counted from the end point `c` in the direction `e`. -/
noncomputable def endPart (e c : ℤ) (l : ℕ) (f : ℝ → X) (t : ℝ) : X :=
  ∑ n ∈ range l, (endCoef l n : ℂ) • (expi ((e * n : ℤ) * t) • coef f (c + e * n))

omit [CompleteSpace X] in
/-- The projection onto an interval is the sum of its two ends. -/
theorem part_eq_ends (a : ℤ) {l : ℕ} (hl : 0 < l) (f : ℝ → X) (t : ℝ) :
    part (Ico a (a + l)) f t = expi (a * t) • endPart 1 a l f t +
      expi ((a + l - 1 : ℤ) * t) • endPart (-1) (a + l - 1) l f t := by
  have hl' : (l : ℝ) ≠ 0 := by positivity
  rw [part_Ico_eq, endPart, endPart, ← sum_range_reflect (fun n : ℕ => (endCoef l n : ℂ) •
    (expi ((-1 * n : ℤ) * t) • coef f (a + l - 1 + -1 * n))) l, smul_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' := mem_range.1 hn
  have e1 : a + l - 1 + -1 * ((l - 1 - n : ℕ) : ℤ) = a + n := by omega
  have e2 : expi ((a + l - 1 : ℤ) * t) * expi ((-1 * ((l - 1 - n : ℕ) : ℤ) : ℤ) * t) = expi ((a + n : ℤ) * t) := by
    rw [← expi_add, ← add_mul, ← Int.cast_add, e1]
  have e3 : expi (a * t) * expi ((1 * n : ℤ) * t) = expi ((a + n : ℤ) * t) := by
    rw [← expi_add]; congr 1; push_cast; ring
  have e4 : (endCoef l n : ℂ) + (endCoef l (l - 1 - n) : ℂ) = 1 := by
    have : ((l - 1 - n : ℕ) : ℝ) = l - 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [← Complex.ofReal_add, endCoef, endCoef, this, ← Complex.ofReal_one]
    congr 1; field_simp; ring
  rw [e1, smul_comm (expi (a * t)), smul_comm (expi ((a + l - 1 : ℤ) * t)), smul_smul (expi (a * t)),
    smul_smul (expi ((a + l - 1 : ℤ) * t)), e2, e3, one_mul, ← add_smul, e4, one_smul]

/-- The kernel of the multiplier `endCoef`: one half of `(1 + e_{-e})` times the Fejér kernel. -/
noncomputable def endKernel (e : ℤ) (l : ℕ) : ℝ → ℂ :=
  trigPoly (Icc (-l : ℤ) l) fun n => (((tri l n + tri l (n + e)) / 2 : ℝ) : ℂ)

theorem lintegral_endKernel_le {e : ℤ} (he : e = 1 ∨ e = -1) {l : ℕ} (hl : 0 < l) :
    ∫⁻ t, ‖endKernel e l t‖ₑ ∂circ ≤ 1 := by
  rw [← lintegral_fejer l hl]
  refine lintegral_mono fun t => ?_
  have h1 : ∑ n ∈ Icc (-l : ℤ) l, expi (n * t) * (tri l (n + e) : ℂ) = expi (-(e * t)) * fejer l t := by
    set F : ℤ → ℂ := fun m => expi (m * t) * (tri l m : ℂ) with hF
    have h0 : ∀ m : ℤ, (l : ℤ) ≤ |m| → F m = 0 := fun m hm => by
      simp only [hF, tri_eq_zero hl hm, Complex.ofReal_zero, mul_zero]
    have h2 : ∑ n ∈ Icc (-l : ℤ) l, F (n + e) = ∑ n ∈ Icc (-l : ℤ) l, F n := by
      rw [← tsum_eq_sum (L := .unconditional ℤ) (s := Icc (-l : ℤ) l) (f := fun n => F (n + e)),
        ← tsum_eq_sum (L := .unconditional ℤ) (s := Icc (-l : ℤ) l) (f := F)]
      · exact (Equiv.addRight e).tsum_eq F
      · intro n hn; refine h0 n ?_
        rw [mem_Icc, ← abs_le] at hn; omega
      · intro n hn; refine h0 _ ?_
        rw [mem_Icc, ← abs_le] at hn
        rcases he with rfl | rfl
        · rcases abs_cases n with h | h <;> rcases abs_cases (n + 1) with h' | h' <;> omega
        · rcases abs_cases n with h | h <;> rcases abs_cases (n + -1) with h' | h' <;> omega
    have h3 : fejer l t = ∑ n ∈ Icc (-l : ℤ) l, F n := rfl
    rw [h3, ← h2, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hF]
    rw [← mul_assoc, ← expi_add]; congr 2; push_cast; ring
  have h4 : endKernel e l t = (1 / 2 : ℂ) * (1 + expi (-(e * t))) * fejer l t := by
    rw [mul_assoc, add_mul, one_mul, ← h1, endKernel, trigPoly, fejer, trigPoly, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [smul_eq_mul]; push_cast; ring
  have h5 : ‖(1 / 2 : ℂ) * (1 + expi (-(e * t)))‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖1 + expi (-(e * t))‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_expi, norm_one]; norm_num)
    have h6 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h6]; linarith
  rw [h4, ← ofReal_norm, ← ofReal_norm, norm_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) h5)

theorem endKernel_coef {e : ℤ} (he : e = 1 ∨ e = -1) {l : ℕ} (hl : 0 < l) (n : ℕ) :
    (tri l (e * n) + tri l (e * n + e)) / 2 = if n < l then endCoef l n else 0 := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have a1 : |e * n| = (n : ℤ) := by rcases he with rfl | rfl <;> simp
  have a2 : |e * n + e| = (n + 1 : ℤ) := by
    rcases he with rfl | rfl
    · rw [one_mul, abs_of_nonneg (by omega)]
    · rw [show (-1 : ℤ) * n + -1 = -(n + 1) by ring, abs_neg, abs_of_nonneg (by omega)]
  split_ifs with h
  · have b1 : |((e * n : ℤ) : ℝ)| = n := by rw [← Int.cast_abs, a1]; simp
    have b2 : |((e * n + e : ℤ) : ℝ)| = n + 1 := by rw [← Int.cast_abs, a2]; simp
    rw [tri_of_le hl (by omega), tri_of_le hl (by omega), b1, b2, endCoef]
    field_simp; ring
  · rw [tri_eq_zero hl (by omega), tri_eq_zero hl (by omega)]; simp

omit [NormedSpace ℂ X] [CompleteSpace X] in
theorem sum_end {e : ℤ} (he : e = 1 ∨ e = -1) (l : ℕ) (F : ℤ → X)
    (hF : ∀ m ∈ Icc (-l : ℤ) l, (∀ n : ℕ, n < l → m ≠ e * n) → F m = 0) :
    ∑ m ∈ Icc (-l : ℤ) l, F m = ∑ n ∈ range l, F (e * n) := by
  classical
  rw [← sum_image (f := F) (g := fun n : ℕ => e * (n : ℤ)) (s := range l)]
  · refine (sum_subset (fun m hm => ?_) fun m hm hm' => hF m hm fun n hn h => hm' ?_).symm
    · obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
      have := mem_range.1 hn
      rw [mem_Icc]
      rcases he with rfl | rfl <;> constructor <;> omega
    · exact mem_image.2 ⟨n, mem_range.2 hn, h.symm⟩
  · intro n _ m _ h
    rcases he with rfl | rfl <;> simp only at h <;> omega

omit [CompleteSpace X] in
theorem continuous_endPart (e c : ℤ) (l : ℕ) (f : ℝ → X) : Continuous (endPart e c l f) := by
  unfold endPart; fun_prop

omit [CompleteSpace X] in
theorem bd_endPart (e c : ℤ) (l : ℕ) (f : ℝ → X) : Bd (endPart e c l f) := by
  unfold endPart
  refine Bd.sum _ fun n _ => ?_
  have := ((bd_const (coef f (c + e * n))).expi_smul ((e * n : ℤ) : ℝ)).const_smul (endCoef l n : ℂ)
  exact this

omit [CompleteSpace X] in
theorem endPart_add {f g : ℝ → X} (hf : Bd f) (hg : Bd g) (e c : ℤ) (l : ℕ) (t : ℝ) :
    endPart e c l (fun s => f s + g s) t = endPart e c l f t + endPart e c l g t := by
  simp only [endPart, coef_add hf hg, smul_add, sum_add_distrib]

/-- The ends of a projection are controlled by the projection. -/
theorem circleNorm_endPart_le {p : ℝ} (hp : 1 < p) (a : ℤ) {l : ℕ} (hl : 0 < l) (f : ℝ → X) {e c : ℤ}
    (hec : e = 1 ∧ c = a ∨ e = -1 ∧ c = a + l - 1) :
    circleNorm p (endPart e c l f) ≤ circleNorm p (part (Ico a (a + l)) f) := by
  have he : e = 1 ∨ e = -1 := hec.imp And.left And.left
  have hp0 : 0 < p := by linarith
  set g : ℝ → X := part (Ico a (a + l)) f with hg
  have hgB : Bd g := bd_part _ _
  have hg' : Bd fun t => expi (-(c * t)) • g t := by simpa only [neg_mul] using hgB.expi_smul (-c : ℝ)
  have h1 : endPart e c l f = conv (endKernel e l) fun t => expi (-(c * t)) • g t := by
    funext t
    rw [endKernel, conv_trigPoly _ _ hg', trigPoly, sum_end he]
    · refine sum_congr rfl fun n hn => ?_
      have hn' := mem_range.1 hn
      rw [endKernel_coef he hl, if_pos hn', coef_expi_smul, hg, part, coef_trigPoly, if_pos, smul_comm,
        add_comm (e * (n : ℤ)) c]
      rw [mem_Ico]
      rcases hec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro m _ hm
      rw [coef_expi_smul, hg, part, coef_trigPoly, if_neg, smul_zero, smul_zero]
      rw [mem_Ico]
      rintro ⟨h2, h3⟩
      rcases hec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hm m.toNat (by omega) (by omega)
      · exact hm (-m).toNat (by omega) (by omega)
  rw [h1]
  refine (young hp (continuous_trigPoly _ _) (trigPoly_periodic _ _) (exists_norm_trigPoly _ _) hg'
    (lintegral_endKernel_le he hl)).trans (le_of_eq ?_)
  rw [one_mul]
  exact circleNorm_congr hp0 hg'.meas hgB.meas fun t => by rw [norm_smul, norm_expi, one_mul]

omit [CompleteSpace X] in
theorem enorm_conv_le_bound {κ : ℝ → ℂ} (hκ : Continuous κ) (hper : Function.Periodic κ 1)
    (h1 : ∫⁻ x, ‖κ x‖ₑ ∂circ ≤ 1) {f : ℝ → X} {B : ℝ≥0∞} (hB : ∀ t, ‖f t‖ₑ ≤ B) (t : ℝ) :
    ‖conv κ f t‖ₑ ≤ B := by
  have hperG : Function.Periodic (fun x => ‖κ x‖ₑ) 1 := fun x => by simp only [hper x]
  calc ‖conv κ f t‖ₑ ≤ ∫⁻ s, ‖κ (t - s) • f s‖ₑ ∂circ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s, ‖κ (t - s)‖ₑ * B ∂circ := lintegral_mono fun s => by
        rw [eNorm_smul]; gcongr; exact hB s
    _ = (∫⁻ s, ‖κ (t - s)‖ₑ ∂circ) * B :=
        lintegral_mul_const _ (by fun_prop : Continuous fun s => κ (t - s)).measurable.eNorm
    _ ≤ 1 * B := by
        gcongr
        exact (lintegral_circ_sub_left hperG t).le.trans h1
    _ = B := one_mul B

/-- **The ends of the projections map bounded functions to functions of bounded mean oscillation**,
uniformly in the interval. -/
theorem SingleBound.osc_endPart_le {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (h : SingleBound X p C) {e : ℤ}
    (he : e = 1 ∨ e = -1) (c : ℤ) {l : ℕ} (hl : 0 < l) {f : ℝ → X} (hf : Bd f) {B : ℝ≥0∞}
    (hB : ∀ t, ‖f t‖ₑ ≤ B) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    osc k (endPart e c l f) t ≤ (8 * C + 52) * B := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, h0, h1, h2⟩ := exists_abel_parameter l (fun n => ‖(endCoef l n : ℂ) • coef f (c + e * n)‖)
    (by positivity : (0 : ℝ) < ε / 2)
  have hf' : Bd fun t => expi (-(c * t)) • f t := by simpa only [neg_mul] using hf.expi_smul (-c : ℝ)
  set G : ℝ → X := conv (endKernel e l) fun t => expi (-(c * t)) • f t with hG
  have hGt : G = trigPoly (Icc (-l : ℤ) l) fun n =>
      (((tri l n + tri l (n + e)) / 2 : ℝ) : ℂ) • coef f (n + c) := by
    funext s
    rw [hG, endKernel, conv_trigPoly _ _ hf']
    simp only [coef_expi_smul]
  have hGB : Bd G := by rw [hGt]; exact bd_trigPoly _ _
  have hGle : ∀ s, ‖G s‖ₑ ≤ B := enorm_conv_le_bound (continuous_trigPoly _ _) (trigPoly_periodic _ _)
    (lintegral_endKernel_le he hl) fun s => by
      rw [← ofReal_norm, norm_smul, norm_expi, one_mul, ofReal_norm]; exact hB s
  have hcz := czKernel_abel he h0 h1
  set F : ℝ → X := conv (IntervalDecompositionExtrapolation.abel e ρ) G with hF
  have hFs : ∀ s, F s = ∑ n ∈ range l, (ρ : ℂ) ^ n •
      ((endCoef l n : ℂ) • (expi ((e * n : ℤ) * s) • coef f (c + e * n))) := by
    intro s
    refine (hasSum_abel e h0 h1 hGB s).unique ?_
    have h3 : ∀ n : ℕ, coef G (e * n) = if n < l then (endCoef l n : ℂ) • coef f (c + e * n) else 0 := by
      intro n
      rw [hGt, coef_trigPoly, endKernel_coef he hl]
      by_cases hn : n < l
      · rw [if_pos, if_pos hn, if_pos hn, add_comm c]
        rw [mem_Icc]; rcases he with rfl | rfl <;> constructor <;> omega
      · simp [hn]
    have h4 : ∀ n : ℕ, (ρ : ℂ) ^ n • (expi ((e * n : ℤ) * s) • coef G (e * n)) =
        if n < l then (ρ : ℂ) ^ n • ((endCoef l n : ℂ) • (expi ((e * n : ℤ) * s) • coef f (c + e * n))) else 0 := by
      intro n
      rw [h3]
      split_ifs
      · rw [smul_comm (expi _)]
      · simp
    simp only [h4]
    have h5 := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range l) (f := fun n : ℕ =>
      if n < l then (ρ : ℂ) ^ n • ((endCoef l n : ℂ) • (expi ((e * n : ℤ) * s) • coef f (c + e * n))) else 0)
      fun n hn => if_neg (by simpa using hn)
    refine (Eq.subst (motive := fun x => HasSum _ x) ?_ h5)
    exact sum_congr rfl fun n hn => if_pos (mem_range.1 hn)
  have hFB : Bd F := by
    have : F = fun s => ∑ n ∈ range l, (ρ : ℂ) ^ n •
      ((endCoef l n : ℂ) • (expi ((e * n : ℤ) * s) • coef f (c + e * n))) := funext hFs
    rw [this]
    refine Bd.sum _ fun n _ => ?_
    exact (((bd_const (coef f (c + e * n))).expi_smul ((e * n : ℤ) : ℝ)).const_smul _).const_smul _
  have hE := bd_endPart e c l f
  have hdiff : ∀ s, ‖endPart e c l f s - F s‖ₑ ≤ ENNReal.ofReal (ε / 2) := by
    intro s
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ h2.le)
    rw [hFs, endPart, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    set v := (endCoef l n : ℂ) • (expi ((e * n : ℤ) * s) • coef f (c + e * n)) with hv
    have e5 : v - (ρ : ℂ) ^ n • v = ((1 - ρ ^ n : ℝ) : ℂ) • v := by
      push_cast; rw [sub_smul, one_smul]
    rw [e5, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1.le)), hv,
      norm_smul, norm_smul, norm_expi, one_mul, ← norm_smul]
  have hsum : endPart e c l f = fun s => F s + (endPart e c l f s - F s) := by funext s; abel
  rw [hsum]
  refine (osc_add_le hFB (hE.sub hFB) k t).trans (add_le_add ?_ ?_)
  · exact osc_conv_le hcz hp (fun g hg => h.abel hp he h0 h1 g hg) hGB hGle k ht
  · refine (osc_le (hE.sub hFB) k t 0).trans ?_
    simp only [sub_zero]
    calc 2 * dmean k (fun s => ‖endPart e c l f s - F s‖ₑ) t ≤ 2 * ENNReal.ofReal (ε / 2) := by
          gcongr
          exact (dmean_mono hdiff t).trans (dmean_const k _ t).le
      _ = ε := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num),
            ENNReal.ofReal_coe_nnreal]

end vector

end IntervalDecompositionExtrapolation
