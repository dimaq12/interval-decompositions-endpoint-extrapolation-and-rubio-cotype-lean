import IntervalDecompositionExtrapolation.Dyadic

/-!
# Calderón-Zygmund estimates on the circle

Convolution kernels on the circle with the regularity of the Cauchy kernel.  If such a convolution is
bounded on `L^p(X)` for one exponent `p > 1`, then it is of weak type `(1, 1)` and maps bounded functions
to functions of bounded mean oscillation.  The Abel regularisations of the two Riesz projections are of
this form, uniformly in the parameter.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### The chordal distance -/

theorem norm_expi_sub_expi (x y : ℝ) : ‖expi x - expi y‖ = ‖1 - expi (y - x)‖ := by
  have : expi x - expi y = expi x * (1 - expi (y - x)) := by
    rw [mul_sub, mul_one, ← expi_add]; congr 2; ring
  rw [this, norm_mul, norm_expi, one_mul]

theorem norm_one_sub_expi_neg (x : ℝ) : ‖1 - expi (-x)‖ = ‖1 - expi x‖ := by
  rw [← conj_expi, ← Complex.norm_conj (1 - expi x), map_sub, map_one]

theorem norm_one_sub_expi_eq (y : ℝ) : ‖1 - expi y‖ = 2 * |Real.sin (π * y)| := by
  rw [norm_sub_rev, expi, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_two]
  congr 3
  ring

theorem norm_one_sub_expi_le (y : ℝ) : ‖1 - expi y‖ ≤ 2 * π * |y| := by
  rw [norm_one_sub_expi_eq, mul_assoc]
  gcongr
  refine (Real.abs_sin_le_abs).trans ?_
  rw [abs_mul, abs_of_pos Real.pi_pos]

theorem le_norm_one_sub_expi {y : ℝ} (hy : |y| ≤ 1 / 2) : 4 * |y| ≤ ‖1 - expi y‖ := by
  have hpi := Real.pi_pos
  have h2 : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    nlinarith
  have h3 := Real.mul_abs_le_abs_sin h2
  rw [norm_one_sub_expi_eq]
  rw [abs_mul, abs_of_pos hpi] at h3
  have h4 : 2 / π * (π * |y|) = 2 * |y| := by field_simp
  linarith

theorem periodic_chord : Function.Periodic (fun y => ‖1 - expi y‖) 1 := fun y => by
  have := expi_add_intCast y 1
  simp only [Int.cast_one] at this
  simp only [this]

/-- The arc of points at chordal distance at most `2 π δ` from `u`. -/
def nearArc (u δ : ℝ) : Set ℝ := {t | ‖1 - expi (t - u)‖ ≤ 2 * π * δ}

theorem measurableSet_nearArc (u δ : ℝ) : MeasurableSet (nearArc u δ) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem circ_nearArc_le (u : ℝ) {δ : ℝ} (hδ : 0 < δ) : circ (nearArc u δ) ≤ ENNReal.ofReal (4 * δ) := by
  set G : ℝ → ℝ≥0∞ := {y | ‖1 - expi y‖ ≤ 2 * π * δ}.indicator 1 with hG
  have hper : Function.Periodic G 1 := fun y => by
    simp only [hG, Set.indicator, Set.mem_ofPred_eq, periodic_chord y, Pi.one_apply]
  have h1 : circ (nearArc u δ) = ∫⁻ t, G (t - u) ∂circ := by
    rw [← lintegral_indicator_one (measurableSet_nearArc u δ)]; rfl
  rw [h1, lintegral_circ_sub_right hper, ← lintegral_period hper (-(1 / 2))]
  have h2 : ∀ y ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), G y ≤
      (Set.Icc (-(2 * δ)) (2 * δ)).indicator 1 y := by
    intro y hy
    by_cases h : ‖1 - expi y‖ ≤ 2 * π * δ
    · have h3 := le_norm_one_sub_expi (y := y) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h4 : |y| ≤ 2 * δ := by nlinarith [Real.pi_lt_four]
      have h5 : y ∈ Set.Icc (-(2 * δ)) (2 * δ) := abs_le.1 h4
      rw [Set.indicator_of_mem h5, hG]
      exact Set.indicator_le_self' (fun _ _ => zero_le) y
    · rw [hG, Set.indicator_of_notMem (by exact h)]; exact zero_le
  refine (setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall h2)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The part of the kernel `δ / |t - u|²` outside the arc. -/
noncomputable def farWeight (u δ : ℝ) : ℝ → ℝ≥0∞ :=
  (nearArc u δ)ᶜ.indicator fun t => ENNReal.ofReal (δ / ‖1 - expi (t - u)‖ ^ 2)

theorem measurable_farWeight (u δ : ℝ) : Measurable (farWeight u δ) := by
  refine Measurable.indicator ?_ (measurableSet_nearArc u δ).compl
  have : Measurable fun t : ℝ => ‖1 - expi (t - u)‖ := (by fun_prop : Continuous _).measurable
  fun_prop

set_option maxHeartbeats 1000000 in
theorem lintegral_farWeight_le (u : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∫⁻ t, farWeight u δ t ∂circ ≤ 1 := by
  set G : ℝ → ℝ≥0∞ := {y | ‖1 - expi y‖ ≤ 2 * π * δ}ᶜ.indicator
    fun y => ENNReal.ofReal (δ / ‖1 - expi y‖ ^ 2) with hG
  have hper : Function.Periodic G 1 := fun y => by
    simp only [hG, Set.indicator, Set.mem_compl_iff, Set.mem_ofPred_eq, periodic_chord y]
  have h1 : ∫⁻ t, farWeight u δ t ∂circ = ∫⁻ t, G (t - u) ∂circ := rfl
  rw [h1, lintegral_circ_sub_right hper, ← lintegral_period hper (-(1 / 2))]
  set H : ℝ → ℝ≥0∞ := (Set.Ici δ).indicator fun y => ENNReal.ofReal (δ / 16) * ENNReal.ofReal (y ^ (-1 - 1 : ℝ))
    with hH
  have hHm : Measurable H := ((measurable_ofReal_rpow _).const_mul _).indicator measurableSet_Ici
  have hHi : ∫⁻ y, H y = ENNReal.ofReal (1 / 16) := by
    rw [hH, lintegral_indicator measurableSet_Ici, lintegral_const_mul _ (measurable_ofReal_rpow _),
      lintegral_Ici_rpow one_pos hδ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg_one]; field_simp
  have h2 : ∀ y ∈ Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), G y ≤ H y + H (-y) := by
    intro y hy
    by_cases h : ‖1 - expi y‖ ≤ 2 * π * δ
    · rw [hG, Set.indicator_of_notMem (by simpa using h)]; exact zero_le
    · rw [hG, Set.indicator_of_mem (by exact h)]
      rw [not_le] at h
      have h3 := le_norm_one_sub_expi (y := y) (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      have h4 : δ < |y| := by
        have := h.trans_le (norm_one_sub_expi_le y)
        exact lt_of_mul_lt_mul_left this (by positivity)
      have h5 : ENNReal.ofReal (δ / ‖1 - expi y‖ ^ 2) ≤ H |y| := by
        rw [hH, Set.indicator_of_mem (Set.mem_Ici.2 h4.le), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h6 : 0 < |y| := hδ.trans h4
        have e : |y| ^ (-1 - 1 : ℝ) = (|y| ^ 2)⁻¹ := by
          rw [show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h6.le, Real.rpow_natCast]
        rw [e, ← div_eq_mul_inv, div_div]
        gcongr
        nlinarith
      refine h5.trans ?_
      rcases abs_choice y with h7 | h7 <;> rw [h7]
      · exact le_self_add
      · exact le_add_self
  refine (setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall h2)).trans ?_
  refine (setLIntegral_le_lintegral _ _).trans ?_
  rw [lintegral_add_left hHm]
  have h8 : ∫⁻ y, H (-y) = ∫⁻ y, H y := (Measure.measurePreserving_neg volume).lintegral_comp hHm
  rw [h8, hHi, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-! ### Kernels -/

/-- Bounded continuous kernels on the circle with the regularity of the Cauchy kernel. -/
structure CZKernel (κ : ℝ → ℂ) : Prop where
  cont : Continuous κ
  per : Function.Periodic κ 1
  bdd : ∃ M, ∀ x, ‖κ x‖ ≤ M
  smooth : ∀ x y, ‖κ x - κ y‖ * (‖1 - expi x‖ * ‖1 - expi y‖) ≤ 4 * ‖expi x - expi y‖

theorem CZKernel.diff_le {κ : ℝ → ℂ} (hκ : CZKernel κ) {x y δ : ℝ} (hδ : 0 < δ)
    (h1 : ‖expi x - expi y‖ ≤ π * δ) (h2 : 2 * π * δ < ‖1 - expi y‖) :
    ‖κ x - κ y‖ ≤ 26 * (δ / ‖1 - expi y‖ ^ 2) := by
  set A := ‖1 - expi y‖
  have hpi := Real.pi_pos
  have hA : 0 < A := lt_trans (by positivity) h2
  have h3 : A ≤ ‖1 - expi x‖ + ‖expi x - expi y‖ := by
    have : 1 - expi y = (1 - expi x) + (expi x - expi y) := by ring
    simp only [A]; rw [this]; exact norm_add_le _ _
  have h4 : A / 2 ≤ ‖1 - expi x‖ := by nlinarith
  have h5 := hκ.smooth x y
  have h6 : ‖κ x - κ y‖ * (A / 2 * A) ≤ 4 * (π * δ) :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hA.le) (norm_nonneg _)).trans
      (h5.trans (by linarith))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_d2]

/-- The centre of a dyadic interval. -/
noncomputable def center (k : ℕ) (j : ℤ) : ℝ := (j - 1 / 2) / 2 ^ k

theorem chord_center_le {k : ℕ} {j : ℤ} {s : ℝ} (hs : s ∈ cell k j) :
    ‖expi s - expi (center k j)‖ ≤ π * (1 / 2) ^ k := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : |center k j - s| ≤ 1 / 2 * (1 / 2) ^ k := by
    rw [cell, Set.mem_Ioc] at hs
    have e : (1 / 2 : ℝ) ^ k = 1 / 2 ^ k := by rw [div_pow, one_pow]
    have e1 : ((j : ℝ) - 1) / 2 ^ k = center k j - 1 / 2 * (1 / 2 ^ k) := by rw [center]; ring
    have e2 : (j : ℝ) / 2 ^ k = center k j + 1 / 2 * (1 / 2 ^ k) := by rw [center]; ring
    rw [e1, e2] at hs
    rw [e, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  rw [norm_expi_sub_expi]
  refine (norm_one_sub_expi_le _).trans ?_
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)
  linarith

theorem ofReal_half_pow (k : ℕ) : ENNReal.ofReal ((1 / 2) ^ k) = (2 ^ k)⁻¹ := by
  rw [one_div, inv_pow, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat]

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A function with mean zero on a dyadic interval is mapped to a function with quadratic decay. -/
theorem enorm_conv_bad_le {κ : ℝ → ℂ} (hκ : CZKernel κ) {k : ℕ} {j : ℤ} {b : ℝ → X} (hb : Bd b)
    (hb0 : ∀ s, s ∉ cell k j → b s = 0) (hb1 : ∫ s, b s ∂circ = 0) {t : ℝ}
    (ht : t ∉ nearArc (center k j) ((1 / 2) ^ k)) :
    ‖conv κ b t‖ₑ ≤ 26 * farWeight (center k j) ((1 / 2) ^ k) t * ∫⁻ s, ‖b s‖ₑ ∂circ := by
  set u := center k j
  set δ : ℝ := (1 / 2) ^ k
  have hδ : 0 < δ := by positivity
  have ht' : 2 * π * δ < ‖1 - expi (t - u)‖ := not_le.1 ht
  have h1 : conv κ b t = ∫ s, (κ (t - s) - κ (t - u)) • b s ∂circ := by
    simp only [sub_smul]
    have hi : Integrable (fun s => κ (t - u) • b s) circ := hb.integrable.smul _
    rw [integral_sub (integrable_conv hκ.cont hκ.bdd hb t) hi, integral_smul, hb1,
      smul_zero, sub_zero, conv]
  have h2 : farWeight u δ t = ENNReal.ofReal (δ / ‖1 - expi (t - u)‖ ^ 2) := by
    rw [farWeight, Set.indicator_of_mem (by exact ht)]
  rw [h1, h2, ← lintegral_const_mul _ hb.meas.eNorm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
  by_cases hs : s ∈ cell k j
  · rw [eNorm_smul]
    gcongr
    have h3 : ‖expi (t - s) - expi (t - u)‖ ≤ π * δ := by
      rw [norm_expi_sub_expi, show t - u - (t - s) = s - u by ring, ← norm_expi_sub_expi, norm_sub_rev]
      exact chord_center_le hs
    have h4 := hκ.diff_le hδ h3 ht'
    rw [← ofReal_norm, show (26 : ℝ≥0∞) = ENNReal.ofReal 26 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h4
  · simp [hb0 s hs]

/-- **From bounded functions to bounded mean oscillation.** -/
theorem osc_conv_le {κ : ℝ → ℂ} (hκ : CZKernel κ) {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hC : ∀ g : ℝ → X, Bd g → circleNorm p (conv κ g) ≤ C * circleNorm p g) {g : ℝ → X} (hg : Bd g)
    {B : ℝ≥0∞} (hB : ∀ t, ‖g t‖ₑ ≤ B) (k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    osc k (conv κ g) t ≤ (8 * C + 52) * B := by
  have hp0 : 0 < p := by linarith
  set j := idx k t with hj
  have hjm : j ∈ Icc (1 : ℤ) (2 ^ k) := idx_mem ht
  set u := center k j with hu
  set δ : ℝ := (1 / 2) ^ k with hδd
  have hδ : 0 < δ := by positivity
  set A := nearArc u δ with hA
  have hAm : MeasurableSet A := measurableSet_nearArc u δ
  set g1 := A.indicator g
  set g2 := Aᶜ.indicator g
  have hg1 : Bd g1 := hg.indicator hAm
  have hg2 : Bd g2 := hg.indicator hAm.compl
  have hsplit : ∀ s, conv κ g s = conv κ g1 s + conv κ g2 s := fun s => by
    rw [← conv_add hκ.cont hκ.bdd hg1 hg2]
    congr 1; funext x; exact (congrFun (Set.indicator_self_add_compl A g) x).symm
  have hFb : Bd (conv κ g) := by
    obtain ⟨M, hM⟩ := hκ.bdd
    obtain ⟨M', hM'⟩ := hg.bound
    refine ⟨(continuous_conv hκ.cont hκ.bdd hg).stronglyMeasurable, M * M', fun s => ?_⟩
    refine (norm_integral_le_of_norm_le_const (C := M * M') (Filter.Eventually.of_forall fun x => ?_)).trans
      (by simp)
    rw [norm_smul]
    exact mul_le_mul (hM _) (hM' x) (norm_nonneg _) ((norm_nonneg _).trans (hM (s - x)))
  -- the distant part is almost constant
  have hfar : ∀ s ∈ cell k j, ‖conv κ g2 s - conv κ g2 u‖ₑ ≤ 26 * B := by
    intro s hs
    have h1 : conv κ g2 s - conv κ g2 u = ∫ x, (κ (s - x) - κ (u - x)) • g2 x ∂circ := by
      simp only [sub_smul]
      rw [integral_sub (integrable_conv hκ.cont hκ.bdd hg2 s) (integrable_conv hκ.cont hκ.bdd hg2 u)]; rfl
    rw [h1]
    calc _ ≤ ∫⁻ x, ‖(κ (s - x) - κ (u - x)) • g2 x‖ₑ ∂circ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ x, 26 * B * farWeight u δ x ∂circ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ A
          · simp [g2, hx]
          · have hx' : 2 * π * δ < ‖1 - expi (u - x)‖ := by
              have hx0 : ¬ ‖1 - expi (x - u)‖ ≤ 2 * π * δ := hx
              have := not_le.1 hx0
              rwa [← norm_one_sub_expi_neg, neg_sub] at this
            have h3 : ‖expi (s - x) - expi (u - x)‖ ≤ π * δ := by
              rw [norm_expi_sub_expi, show u - x - (s - x) = u - s by ring, ← norm_expi_sub_expi]
              exact chord_center_le hs
            have h4 := hκ.diff_le hδ h3 hx'
            have h5 : farWeight u δ x = ENNReal.ofReal (δ / ‖1 - expi (u - x)‖ ^ 2) := by
              rw [farWeight, Set.indicator_of_mem (by exact hx), ← norm_one_sub_expi_neg (x - u), neg_sub]
            have h6 : g2 x = g x := Set.indicator_of_mem hx g
            rw [eNorm_smul, h5, h6, mul_right_comm]
            gcongr
            · rw [← ofReal_norm, show (26 : ℝ≥0∞) = ENNReal.ofReal 26 by norm_num,
                ← ENNReal.ofReal_mul (by norm_num)]
              exact ENNReal.ofReal_le_ofReal h4
            · exact hB x
      _ ≤ 26 * B * 1 := by
          rw [lintegral_const_mul _ (measurable_farWeight u δ)]
          gcongr
          exact lintegral_farWeight_le u hδ
      _ = 26 * B := mul_one _
  -- the local part
  have hc1 : Continuous (conv κ g1) := continuous_conv hκ.cont hκ.bdd hg1
  have hloc : dmean k (fun s => ‖conv κ g1 s‖ₑ) t ≤ 4 * C * B := by
    rw [← ENNReal.rpow_le_rpow_iff hp0]
    refine (dmean_rpow_le hp hc1.stronglyMeasurable.eNorm k t).trans ?_
    have h1 : ∫⁻ s, ‖conv κ g1 s‖ₑ ^ p ∂circ ≤ C ^ p * (B ^ p * ENNReal.ofReal (4 * δ)) := by
      rw [← circleNorm_rpow hp0 hc1.stronglyMeasurable]
      refine (ENNReal.rpow_le_rpow (hC g1 hg1) hp0.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, circleNorm_rpow hp0 hg1.meas]
      gcongr
      calc ∫⁻ s, ‖g1 s‖ₑ ^ p ∂circ ≤ ∫⁻ s, A.indicator (fun _ => B ^ p) s ∂circ := by
            refine lintegral_mono fun s => ?_
            by_cases hs : s ∈ A
            · simp only [g1, Set.indicator_of_mem hs]; exact ENNReal.rpow_le_rpow (hB s) hp0.le
            · simp [g1, hs, ENNReal.zero_rpow_of_pos hp0]
        _ = B ^ p * circ A := by rw [lintegral_indicator_const hAm]
        _ ≤ _ := by gcongr; exact circ_nearArc_le u hδ
    calc dmean k (fun s => ‖conv κ g1 s‖ₑ ^ p) t
        ≤ 2 ^ k * ∫⁻ s, ‖conv κ g1 s‖ₑ ^ p ∂circ := by
          rw [dmean]
          refine mul_le_mul_right ?_ _
          rw [← setLIntegral_cell_circ hjm]
          exact setLIntegral_le_lintegral _ _
      _ ≤ 2 ^ k * (C ^ p * (B ^ p * ENNReal.ofReal (4 * δ))) := by gcongr
      _ = 4 * C ^ p * B ^ p := by
          rw [ENNReal.ofReal_mul (by norm_num), hδd, ofReal_half_pow]
          have := two_pow_mul_inv k
          calc _ = (2 ^ k * (2 ^ k)⁻¹) * (ENNReal.ofReal 4 * C ^ p * B ^ p) := by ring
            _ = _ := by rw [this, one_mul]; norm_num
      _ ≤ 4 ^ p * C ^ p * B ^ p := by
          gcongr
          nth_rewrite 1 [← ENNReal.rpow_one 4]
          exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp.le
      _ = (4 * C * B) ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  refine (osc_le hFb k t (conv κ g2 u)).trans ?_
  have h7 : dmean k (fun s => ‖conv κ g s - conv κ g2 u‖ₑ) t ≤ 4 * C * B + 26 * B := by
    refine le_trans ?_ (add_le_add hloc le_rfl)
    rw [← dmean_add_const, dmean, dmean]
    gcongr 2 ^ k * ?_
    refine setLIntegral_mono_ae' (measurableSet_cell _ _) (Filter.Eventually.of_forall fun s hs => ?_)
    have : conv κ g s - conv κ g2 u = conv κ g1 s + (conv κ g2 s - conv κ g2 u) := by rw [hsplit]; abel
    rw [this]
    exact (eNorm_add_le _ _).trans (add_le_add le_rfl (hfar s hs))
  calc _ ≤ 2 * (4 * C * B + 26 * B) := by gcongr
    _ = _ := by ring

/-- The constant in the weak type estimate. -/
noncomputable def weakConst (p : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ := 2 ^ p * C ^ p * 2 ^ (p - 1) * 3 + 4 + 104

theorem weakConst_ne_top {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞} (hC : C ≠ ⊤) : weakConst p C ≠ ⊤ := by
  have h1 : C ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hC
  have h2 : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have h3 : (2 : ℝ≥0∞) ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  unfold weakConst
  finiteness

/-- **The weak type `(1, 1)` estimate** for functions whose norm is constant on the dyadic intervals of
some level. -/
theorem weak_type_conv {κ : ℝ → ℂ} (hκ : CZKernel κ) {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hC : ∀ g : ℝ → X, Bd g → circleNorm p (conv κ g) ≤ C * circleNorm p g) {f : ℝ → X} (hf : Bd f)
    {N : ℕ} (hN : ∀ t, dmean N (fun s => ‖f s‖ₑ) t = ‖f t‖ₑ) (l : ℝ≥0∞) :
    l * circ {t | l < ‖conv κ f t‖ₑ} ≤ weakConst p C * ∫⁻ t, ‖f t‖ₑ ∂circ := by
  classical
  have hp0 : 0 < p := by linarith
  set h : ℝ → ℝ≥0∞ := fun s => ‖f s‖ₑ with hh
  have hhm : Measurable h := hf.meas.eNorm
  set I := ∫⁻ t, h t ∂circ with hI
  have hw1 : 1 ≤ weakConst p C := by
    unfold weakConst
    exact le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 104) le_add_self
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  rcases eq_or_ne l ⊤ with rfl | hlt
  · have : {t | (⊤ : ℝ≥0∞) < ‖conv κ f t‖ₑ} = ∅ := by ext t; simp
    rw [this]; simp
  by_cases hbig : l < I
  · calc l * circ _ ≤ I * 1 := mul_le_mul' hbig.le prob_le_one
      _ ≤ weakConst p C * I := by rw [mul_one]; exact le_mul_of_one_le_left' hw1
  rw [not_lt] at hbig
  -- the stopping intervals
  set Q : Finset ((_ : ℕ) × ℤ) := ((range (N + 1)).sigma fun k => Icc (1 : ℤ) (2 ^ k)).filter
    fun q => cell q.1 q.2 ⊆ stopSet h l q.1 with hQ
  have hQ1 : ∀ q ∈ Q, q.2 ∈ Icc (1 : ℤ) (2 ^ q.1) ∧ q.1 ≤ N ∧ cell q.1 q.2 ⊆ stopSet h l q.1 := by
    intro q hq
    rw [hQ, mem_filter, mem_sigma, mem_range] at hq
    exact ⟨hq.1.2, by omega, hq.2⟩
  have hQd : (Q : Set ((_ : ℕ) × ℤ)).PairwiseDisjoint fun q => cell q.1 q.2 := by
    rintro ⟨k, j⟩ hq ⟨k', j'⟩ hq' hne
    by_cases hk : k = k'
    · subst hk
      exact pairwiseDisjoint_cell k Set.univ (Set.mem_univ j) (Set.mem_univ j') fun h => hne (by rw [h])
    · exact (stopSet_disjoint h l Set.univ (Set.mem_univ k) (Set.mem_univ k') hk).mono
        (hQ1 _ hq).2.2 (hQ1 _ hq').2.2
  have hcov : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k ≤ N, t ∈ stopSet h l k → (⟨k, idx k t⟩ : (_ : ℕ) × ℤ) ∈ Q := by
    intro t ht k hk hts
    rw [hQ, mem_filter, mem_sigma, mem_range]
    exact ⟨⟨by simpa [Nat.lt_succ_iff] using hk, idx_mem ht⟩, fun s hs =>
      isLevel_stopSet h l k t s (mem_cell.1 hs).symm hts⟩
  have hQsum : ∑ q ∈ Q, ∫⁻ t in cell q.1 q.2, h t ≤ I := by
    rw [sum_congr rfl fun q hq => (setLIntegral_cell_circ (hQ1 q hq).1 h).symm,
      ← lintegral_biUnion_finset hQd fun q _ => measurableSet_cell _ _]
    exact setLIntegral_le_lintegral _ _
  -- a point of each interval
  have hpt : ∀ q : (_ : ℕ) × ℤ, ∃ t, idx q.1 t = q.2 := by
    rintro ⟨k, j⟩
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    refine ⟨j / 2 ^ k, ?_⟩
    simp only [idx]
    rw [mul_div_cancel₀ _ h0.ne', Int.ceil_intCast]
  choose τ hτ using hpt
  have hτ' : ∀ q ∈ Q, τ q ∈ stopSet h l q.1 := fun q hq => (hQ1 q hq).2.2 (mem_cell.2 (hτ q))
  set a : (_ : ℕ) × ℤ → X := fun q => avg q.1 f (τ q) with ha
  have ha1 : ∀ q, ‖a q‖ₑ ≤ dmean q.1 h (τ q) := fun q => by
    have := enorm_avg_sub_le hf q.1 (τ q) 0
    simpa only [sub_zero] using this
  have hdm : ∀ q : (_ : ℕ) × ℤ, dmean q.1 h (τ q) * volume (cell q.1 q.2) = ∫⁻ t in cell q.1 q.2, h t := by
    intro q
    rw [dmean, hτ, volume_cell, mul_right_comm, two_pow_mul_inv, one_mul]
  have ha2 : ∀ q ∈ Q, ‖a q‖ₑ ≤ 2 * l := by
    intro q hq
    refine (ha1 q).trans ?_
    obtain ⟨k, j⟩ := q
    have h1 := hτ' _ hq
    have h01 : τ ⟨k, j⟩ ∈ Set.Ioc (0 : ℝ) 1 := cell_subset_unit (hQ1 _ hq).1 (mem_cell.2 (hτ _))
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      rintro rfl
      have := h1.1
      rw [dmean_zero h01] at this
      exact absurd this (not_lt.2 hbig)
    exact (dmean_succ_le i h _).trans (mul_le_mul_right (h1.2 i (Nat.lt_succ_self i)) 2)
  -- the bad functions
  set b : (_ : ℕ) × ℤ → ℝ → X := fun q => (cell q.1 q.2).indicator fun t => f t - a q with hb
  have hbB : ∀ q, Bd (b q) := fun q => (hf.sub (bd_const (a q))).indicator (measurableSet_cell _ _)
  have hb0 : ∀ q s, s ∉ cell q.1 q.2 → b q s = 0 := fun q s hs => Set.indicator_of_notMem hs _
  have hb1 : ∀ q ∈ Q, ∫ s, b q s ∂circ = 0 := by
    intro q hq
    have h0 : (0 : ℝ) < 2 ^ q.1 := by positivity
    have h1 : circ.restrict (cell q.1 q.2) = volume.restrict (cell q.1 q.2) := by
      rw [circ, Measure.restrict_restrict (measurableSet_cell _ _),
        Set.inter_eq_left.2 (cell_subset_unit (hQ1 q hq).1)]
    have h2 : a q = (2 : ℝ) ^ q.1 • ∫ s in cell q.1 q.2, f s := by
      rw [← hτ q]; rfl
    rw [hb, integral_indicator (measurableSet_cell _ _), h1,
      integral_sub (hf.integrableOn_cell _ _) ((bd_const (a q)).integrableOn_cell _ _), setIntegral_const,
      Measure.real, volume_cell, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, h2,
      smul_smul, inv_mul_cancel₀ h0.ne', one_smul, sub_self]
  have hb2 : ∀ q ∈ Q, ∫⁻ s, ‖b q s‖ₑ ∂circ ≤ 2 * ∫⁻ t in cell q.1 q.2, h t := by
    intro q hq
    have h1 : ∀ s, ‖b q s‖ₑ = (cell q.1 q.2).indicator (fun t => ‖f t - a q‖ₑ) s := fun s =>
      eNorm_indicator_eq_indicator_eNorm _ _
    simp only [h1]
    rw [lintegral_indicator (measurableSet_cell _ _), setLIntegral_cell_circ (hQ1 q hq).1]
    calc ∫⁻ t in cell q.1 q.2, ‖f t - a q‖ₑ ≤ ∫⁻ t in cell q.1 q.2, (h t + ‖a q‖ₑ) :=
          lintegral_mono fun t => eNorm_sub_le
      _ = (∫⁻ t in cell q.1 q.2, h t) + ‖a q‖ₑ * volume (cell q.1 q.2) := by
          rw [lintegral_add_left hhm, setLIntegral_const]
      _ ≤ (∫⁻ t in cell q.1 q.2, h t) + ∫⁻ t in cell q.1 q.2, h t := by
          gcongr
          rw [← hdm q]
          gcongr
          exact ha1 q
      _ = _ := (two_mul _).symm
  have hbsum : ∑ q ∈ Q, ∫⁻ s, ‖b q s‖ₑ ∂circ ≤ 2 * I :=
    (sum_le_sum hb2).trans (by rw [← mul_sum]; gcongr)
  -- the good function
  set B : ℝ → X := fun t => ∑ q ∈ Q, b q t with hBd
  have hBB : Bd B := Bd.sum Q fun q _ => hbB q
  set g : ℝ → X := fun t => f t - B t with hg
  have hgB : Bd g := hf.sub hBB
  have hg1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g t‖ₑ ≤ 2 * l := by
    intro t ht
    by_cases hts : ∃ k ≤ N, t ∈ stopSet h l k
    · obtain ⟨k, hk, hts⟩ := hts
      have hq := hcov t ht k hk hts
      have h1 : B t = b ⟨k, idx k t⟩ t := by
        refine sum_eq_single_of_mem _ hq fun q' hq' hne => hb0 q' t fun htq => ?_
        exact Set.disjoint_left.1 (hQd hq' hq hne) htq (mem_cell_idx k t)
      have h2 : g t = a ⟨k, idx k t⟩ := by
        simp only [hg]
        rw [h1, hb]
        simp only
        rw [Set.indicator_of_mem (mem_cell_idx k t)]; abel
      rw [h2]
      exact ha2 _ hq
    · have h1 : B t = 0 := sum_eq_zero fun q hq => hb0 q t fun htq =>
        hts ⟨q.1, (hQ1 q hq).2.1, (hQ1 q hq).2.2 htq⟩
      have h2 : ¬ l < dmax N h t := fun hlt' => by
        have : t ∈ {t | l < dmax N h t} := hlt'
        rw [lt_dmax_eq] at this
        simp only [Set.mem_iUnion, exists_prop, mem_range, Nat.lt_succ_iff] at this
        exact hts this
      simp only [hg]
      rw [h1, sub_zero, ← hN t]
      refine ((dmean_le_dmax le_rfl h t).trans (not_lt.1 h2)).trans ?_
      rw [two_mul]; exact le_self_add
  have hg2 : ∫⁻ t, ‖g t‖ₑ ∂circ ≤ 3 * I := by
    calc ∫⁻ t, ‖g t‖ₑ ∂circ ≤ ∫⁻ t, (h t + ∑ q ∈ Q, ‖b q t‖ₑ) ∂circ :=
          lintegral_mono fun t => eNorm_sub_le.trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ = I + ∑ q ∈ Q, ∫⁻ t, ‖b q t‖ₑ ∂circ := by
          rw [lintegral_add_left hhm, lintegral_finsetSum _ fun q _ => (hbB q).meas.eNorm]
      _ ≤ I + 2 * I := by gcongr
      _ = 3 * I := by ring
  have hl2 : l / 2 ≠ 0 := by simp [hl0]
  have hl2t : l / 2 ≠ ⊤ := ENNReal.div_ne_top hlt (by simp)
  have hgood : l * circ {t | l / 2 < ‖conv κ g t‖ₑ} ≤ 2 ^ p * C ^ p * 2 ^ (p - 1) * 3 * I := by
    have hcg : Continuous (conv κ g) := continuous_conv hκ.cont hκ.bdd hgB
    have h1 : (l / 2) ^ p * circ {t | l / 2 < ‖conv κ g t‖ₑ} ≤ C ^ p * ((2 * l) ^ (p - 1) * (3 * I)) := by
      calc _ ≤ (l / 2) ^ p * circ {t | (l / 2) ^ p ≤ ‖conv κ g t‖ₑ ^ p} := by
            gcongr (l / 2) ^ p * circ ?_
            exact fun t ht => ENNReal.rpow_le_rpow (le_of_lt ht) hp0.le
        _ ≤ ∫⁻ t, ‖conv κ g t‖ₑ ^ p ∂circ :=
            mul_meas_ge_le_lintegral (hcg.stronglyMeasurable.eNorm.pow_const p) _
        _ ≤ C ^ p * ∫⁻ t, ‖g t‖ₑ ^ p ∂circ := by
            rw [← circleNorm_rpow hp0 hcg.stronglyMeasurable, ← circleNorm_rpow hp0 hgB.meas,
              ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
            exact ENNReal.rpow_le_rpow (hC g hgB) hp0.le
        _ ≤ C ^ p * ∫⁻ t, (2 * l) ^ (p - 1) * ‖g t‖ₑ ∂circ := by
            gcongr C ^ p * ?_
            refine setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht => ?_)
            calc ‖g t‖ₑ ^ p = ‖g t‖ₑ ^ (p - 1) * ‖g t‖ₑ := by
                  nth_rewrite 3 [← ENNReal.rpow_one ‖g t‖ₑ]
                  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]; congr 1; ring
              _ ≤ _ := by gcongr; exact hg1 t ht
        _ ≤ _ := by
            rw [lintegral_const_mul _ hgB.meas.eNorm]
            gcongr
    have e1 : (l / 2) ^ p * 2 ^ p = l * l ^ (p - 1) := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.div_mul_cancel (by simp) (by simp)]
      nth_rewrite 2 [← ENNReal.rpow_one l]
      rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith)]; congr 1; ring
    have hlp : l ^ (p - 1) ≠ 0 := by
      simp [ENNReal.rpow_eq_zero_iff, hl0, hlt]
    have hlp' : l ^ (p - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hlt
    rw [← ENNReal.mul_le_mul_iff_right hlp hlp']
    calc l ^ (p - 1) * (l * circ {t | l / 2 < ‖conv κ g t‖ₑ})
        = 2 ^ p * ((l / 2) ^ p * circ {t | l / 2 < ‖conv κ g t‖ₑ}) := by
          rw [← mul_assoc, mul_comm (l ^ (p - 1)), ← e1]; ring
      _ ≤ 2 ^ p * (C ^ p * ((2 * l) ^ (p - 1) * (3 * I))) := by gcongr
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 1)]; ring
  -- the exceptional set
  set E : Set ℝ := ⋃ q ∈ Q, nearArc (center q.1 q.2) ((1 / 2) ^ q.1) with hE
  have hEm : MeasurableSet E := Finset.measurableSet_biUnion _ fun q _ => measurableSet_nearArc _ _
  have hEle : l * circ E ≤ 4 * I := by
    calc l * circ E ≤ l * ∑ q ∈ Q, 4 * volume (cell q.1 q.2) := by
          gcongr
          refine (measure_biUnion_finset_le _ _).trans (sum_le_sum fun q _ => ?_)
          refine (circ_nearArc_le _ (by positivity)).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_mul (by norm_num), ofReal_half_pow, volume_cell]; norm_num
      _ = 4 * ∑ q ∈ Q, l * volume (cell q.1 q.2) := by
          rw [mul_sum, mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ ≤ 4 * ∑ q ∈ Q, ∫⁻ t in cell q.1 q.2, h t := by
          gcongr with q hq
          rw [← hdm q]
          gcongr
          exact (hτ' q hq).1.le
      _ ≤ 4 * I := by gcongr
  have hbad : l * circ ({t | l / 2 < ‖conv κ B t‖ₑ} \ E) ≤ 104 * I := by
    have hcB : Continuous (conv κ B) := continuous_conv hκ.cont hκ.bdd hBB
    have hSm : MeasurableSet {t | l / 2 < ‖conv κ B t‖ₑ} :=
      measurableSet_lt measurable_const hcB.stronglyMeasurable.eNorm
    have h1 : l / 2 * circ ({t | l / 2 < ‖conv κ B t‖ₑ} \ E) ≤ 52 * I := by
      calc _ = ∫⁻ _ in {t | l / 2 < ‖conv κ B t‖ₑ} \ E, l / 2 ∂circ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in {t | l / 2 < ‖conv κ B t‖ₑ} \ E, ‖conv κ B t‖ₑ ∂circ :=
            setLIntegral_mono hcB.stronglyMeasurable.eNorm fun t ht => le_of_lt ht.1
        _ ≤ ∫⁻ t, ∑ q ∈ Q, 26 * farWeight (center q.1 q.2) ((1 / 2) ^ q.1) t * ∫⁻ s, ‖b q s‖ₑ ∂circ ∂circ := by
            rw [← lintegral_indicator (hSm.diff hEm)]
            refine lintegral_mono fun t => ?_
            by_cases ht : t ∈ {t | l / 2 < ‖conv κ B t‖ₑ} \ E
            · rw [Set.indicator_of_mem ht, hBd, conv_sum hκ.cont hκ.bdd Q fun q _ => hbB q]
              refine (eNorm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
              refine enorm_conv_bad_le hκ (hbB q) (hb0 q) (hb1 q hq) fun htq => ht.2 ?_
              rw [hE]
              exact Set.mem_biUnion hq htq
            · rw [Set.indicator_of_notMem ht]; exact zero_le
        _ = ∑ q ∈ Q, 26 * (∫⁻ t, farWeight (center q.1 q.2) ((1 / 2) ^ q.1) t ∂circ) * ∫⁻ s, ‖b q s‖ₑ ∂circ := by
            rw [lintegral_finsetSum _ fun q _ => ((measurable_farWeight _ _).const_mul _).mul_const _]
            refine sum_congr rfl fun q _ => ?_
            rw [lintegral_mul_const _ ((measurable_farWeight _ _).const_mul _),
              lintegral_const_mul _ (measurable_farWeight _ _)]
        _ ≤ ∑ q ∈ Q, 26 * 1 * ∫⁻ s, ‖b q s‖ₑ ∂circ := by
            gcongr with q _
            exact lintegral_farWeight_le _ (by positivity)
        _ ≤ 26 * 1 * (2 * I) := by rw [← mul_sum]; gcongr
        _ = 52 * I := by ring
    calc _ = 2 * (l / 2 * circ ({t | l / 2 < ‖conv κ B t‖ₑ} \ E)) := by
          rw [← mul_assoc, ENNReal.mul_div_cancel (by simp) (by simp)]
      _ ≤ 2 * (52 * I) := by gcongr
      _ = 104 * I := by ring
  have hsub : {t | l < ‖conv κ f t‖ₑ} ⊆ {t | l / 2 < ‖conv κ g t‖ₑ} ∪
      (E ∪ {t | l / 2 < ‖conv κ B t‖ₑ} \ E) := by
    intro t ht
    by_contra hcon
    simp only [Set.mem_union, Set.mem_diff, Set.mem_ofPred_eq, not_or, not_and_or, not_not, not_lt] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have h4 : ‖conv κ B t‖ₑ ≤ l / 2 := h3.resolve_right h2
    have h5 : conv κ f t = conv κ g t + conv κ B t := by
      rw [← conv_add hκ.cont hκ.bdd hgB hBB]; congr 1; funext s; simp [hg]
    have ht' : l < ‖conv κ f t‖ₑ := ht
    refine absurd ht' (not_lt.2 ?_)
    rw [h5, ← ENNReal.add_halves l]
    exact (eNorm_add_le _ _).trans (add_le_add h1 h4)
  calc l * circ {t | l < ‖conv κ f t‖ₑ}
      ≤ l * (circ {t | l / 2 < ‖conv κ g t‖ₑ} + (circ E + circ ({t | l / 2 < ‖conv κ B t‖ₑ} \ E))) := by
        gcongr
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))
    _ ≤ 2 ^ p * C ^ p * 2 ^ (p - 1) * 3 * I + (4 * I + 104 * I) := by
        rw [mul_add, mul_add]
        exact add_le_add hgood (add_le_add hEle hbad)
    _ = weakConst p C * I := by rw [weakConst]; ring

end vector

/-! ### Abel kernels -/

/-- The Abel regularisation of the kernel of the Riesz projection (`e = 1`) and of its reflection
(`e = -1`). -/
noncomputable def abel (e : ℤ) (ρ : ℝ) (x : ℝ) : ℂ := (1 - ρ * expi (e * x))⁻¹

theorem norm_one_sub_expi_unit {e : ℤ} (he : e = 1 ∨ e = -1) (x : ℝ) : ‖1 - expi (e * x)‖ = ‖1 - expi x‖ := by
  rcases he with rfl | rfl
  · simp
  · simpa using norm_one_sub_expi_neg x

theorem abel_lower {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (z : ℂ) (hz : ‖z‖ = 1) :
    1 - ρ ≤ ‖1 - ρ * z‖ ∧ ‖1 - z‖ ≤ 2 * ‖1 - ρ * z‖ := by
  have h2 : 1 - ρ ≤ ‖1 - ρ * z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (ρ * z)
    rw [norm_one, norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg h0] at this
    exact this
  refine ⟨h2, ?_⟩
  have h3 : 1 - z = (1 - ρ * z) - ((1 - ρ : ℝ) : ℂ) * z := by push_cast; ring
  have h4 : ‖((1 - ρ : ℝ) : ℂ) * z‖ = 1 - ρ := by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc ‖1 - z‖ ≤ ‖1 - ρ * z‖ + ‖((1 - ρ : ℝ) : ℂ) * z‖ := by rw [h3]; exact norm_sub_le _ _
    _ ≤ _ := by rw [h4]; linarith

theorem abel_ne_zero {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (x : ℝ) : (1 - ρ * expi x : ℂ) ≠ 0 := by
  have := (abel_lower h0 h1 _ (norm_expi x)).1
  exact norm_pos_iff.1 (by linarith)

theorem czKernel_abel {e : ℤ} (he : e = 1 ∨ e = -1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : CZKernel (abel e ρ) where
  cont := by
    unfold abel
    exact Continuous.inv₀ (by fun_prop) fun x => abel_ne_zero h0 h1 _
  per := fun x => by
    simp only [abel]
    rw [mul_add, mul_one, expi_add_intCast]
  bdd := ⟨(1 - ρ)⁻¹, fun x => by
    rw [abel, norm_inv]
    exact inv_anti₀ (by linarith) (abel_lower h0 h1 _ (norm_expi _)).1⟩
  smooth := fun x y => by
    have hx := abel_ne_zero h0 h1 (e * x)
    have hy := abel_ne_zero h0 h1 (e * y)
    have h2 := (abel_lower h0 h1 _ (norm_expi (e * x))).2
    have h3 := (abel_lower h0 h1 _ (norm_expi (e * y))).2
    rw [norm_one_sub_expi_unit he] at h2 h3
    have h4 : abel e ρ x - abel e ρ y =
        ρ * (expi (e * x) - expi (e * y)) / ((1 - ρ * expi (e * x)) * (1 - ρ * expi (e * y))) := by
      rw [abel, abel]; field_simp; ring
    have h5 : ‖expi (e * x) - expi (e * y)‖ = ‖expi x - expi y‖ := by
      rw [norm_expi_sub_expi, norm_expi_sub_expi, ← mul_sub, norm_one_sub_expi_unit he]
    have hx' := norm_pos_iff.2 hx
    have hy' := norm_pos_iff.2 hy
    rw [h4, norm_div, norm_mul, norm_mul, h5, Complex.norm_real, Real.norm_of_nonneg h0, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    calc ρ * ‖expi x - expi y‖ * (‖1 - expi x‖ * ‖1 - expi y‖)
        ≤ 1 * ‖expi x - expi y‖ * ((2 * ‖1 - ρ * expi (e * x)‖) * (2 * ‖1 - ρ * expi (e * y)‖)) := by
          gcongr
      _ = _ := by ring

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- The expansion of the Abel means. -/
theorem hasSum_abel (e : ℤ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {f : ℝ → X} (hf : Bd f) (t : ℝ) :
    HasSum (fun n : ℕ => (ρ : ℂ) ^ n • (expi ((e * n : ℤ) * t) • coef f (e * n))) (conv (abel e ρ) f t) := by
  obtain ⟨M, hM⟩ := hf.bound
  set F : ℕ → ℝ → X := fun n s => ((ρ : ℂ) ^ n * expi ((e * n : ℤ) * t)) • (expi (-((e * n : ℤ) * s)) • f s)
    with hF
  have hFi : ∀ n, Integrable (F n) circ := fun n => (integrable_coef hf (e * n)).smul _
  have hFn : ∀ n s, ‖F n s‖ ≤ ρ ^ n * M := fun n s => by
    rw [hF]; simp only
    rw [norm_smul, norm_smul, norm_mul, norm_expi, norm_expi, mul_one, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h0]
    gcongr; exact hM s
  have hsum : Summable fun n => ∫ s, ‖F n s‖ ∂circ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one h0 h1).mul_right M)
    refine (integral_mono (hFi n).norm (integrable_const (ρ ^ n * M)) (hFn n)).trans (by simp)
  have key := hasSum_integral_of_summable_integral_norm hFi hsum
  have h2 : ∀ s, ∑' n, F n s = abel e ρ (t - s) • f s := by
    intro s
    have hz : ‖(ρ : ℂ) * expi (e * (t - s))‖ < 1 := by
      rw [norm_mul, norm_expi, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1
    have h3 := (hasSum_geometric_of_norm_lt_one hz).smul_const (f s)
    refine HasSum.tsum_eq ?_
    have e0 : (fun n => F n s) = fun n : ℕ => ((ρ : ℂ) * expi (e * (t - s))) ^ n • f s := by
      funext n
      rw [hF]; simp only
      rw [smul_smul, mul_pow, ← expi_natCast_mul, mul_assoc, ← expi_add]
      congr 3; push_cast; ring
    rw [e0]
    exact h3
  simp only [h2] at key
  have h4 : ∀ n, ∫ s, F n s ∂circ = (ρ : ℂ) ^ n • (expi ((e * n : ℤ) * t) • coef f (e * n)) := fun n => by
    rw [hF]; simp only
    rw [integral_smul, smul_smul, coef]
  simp only [h4] at key
  exact key

/-- Bounds for the one-sided partial sums are inherited by the Abel means. -/
theorem circleNorm_abel_le {p : ℝ} (hp : 1 < p) {e : ℤ} (he : e = 1 ∨ e = -1) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {f : ℝ → X} (hf : Bd f)
    {B : ℝ≥0∞} (hB : ∀ K : ℕ,
      circleNorm p (fun t => ∑ n ∈ range K, expi ((e * n : ℤ) * t) • coef f (e * n)) ≤ B) :
    circleNorm p (conv (abel e ρ) f) ≤ B := by
  have hp0 : 0 < p := by linarith
  set U : ℕ → ℝ → X := fun K t => ∑ n ∈ range K, expi ((e * n : ℤ) * t) • coef f (e * n) with hU
  have hUc : ∀ K, Continuous (U K) := fun K => by rw [hU]; fun_prop
  set T : ℕ → ℝ → X := fun K t => ∑ n ∈ range K, (ρ : ℂ) ^ n • (expi ((e * n : ℤ) * t) • coef f (e * n)) with hT
  have hTc : ∀ K, Continuous (T K) := fun K => by rw [hT]; fun_prop
  set V : ℕ → ℝ → X := fun K t => ∑ k ∈ range K, ((ρ ^ k - ρ ^ (k + 1) : ℝ) : ℂ) • U (k + 1) t with hV
  have hVc : ∀ K, Continuous (V K) := fun K => by
    rw [hV]; exact continuous_finsetSum _ fun k _ => (hUc _).const_smul _
  have hTV : ∀ K t, T K t = V K t + ((ρ ^ K : ℝ) : ℂ) • U K t := by
    intro K t
    induction K with
    | zero => simp [hT, hV, hU]
    | succ K ih =>
        have e1 : T (K + 1) t = T K t + (ρ : ℂ) ^ K • (expi ((e * K : ℤ) * t) • coef f (e * K)) := by
          rw [hT]; exact sum_range_succ _ _
        have e2 : V (K + 1) t = V K t + ((ρ ^ K - ρ ^ (K + 1) : ℝ) : ℂ) • U (K + 1) t := by
          rw [hV]; exact sum_range_succ _ _
        have e3 : U (K + 1) t = U K t + expi ((e * K : ℤ) * t) • coef f (e * K) := by
          rw [hU]; exact sum_range_succ _ _
        rw [e1, ih, e2, e3]
        push_cast
        module
  have hVn : ∀ K, circleNorm p (V K) ≤ ENNReal.ofReal (1 - ρ ^ K) * B := by
    intro K
    induction K with
    | zero =>
        have : V 0 = fun _ => 0 := by funext t; simp [hV]
        rw [this]; simp [circleNorm]
    | succ K ih =>
        have e2 : V (K + 1) = fun t => V K t + ((ρ ^ K - ρ ^ (K + 1) : ℝ) : ℂ) • U (K + 1) t := by
          funext t; rw [hV]; exact sum_range_succ _ _
        have h3 : 0 ≤ ρ ^ K - ρ ^ (K + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg h0 K]
        rw [e2]
        refine (circleNorm_add_le hp.le (hVc K).stronglyMeasurable
          ((hUc _).const_smul _).stronglyMeasurable).trans ?_
        refine (add_le_add ih ((circleNorm_const_smul _ _ (hUc _).stronglyMeasurable).trans
          (mul_le_mul_right (hB (K + 1)) _))).trans (le_of_eq ?_)
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h3, ← add_mul, ← ENNReal.ofReal_add _ h3]
        · congr 2; ring
        · linarith [pow_le_one₀ (n := K) h0 h1.le]
  have hTn : ∀ K, circleNorm p (T K) ≤ B := by
    intro K
    have h3 : 0 ≤ ρ ^ K := pow_nonneg h0 K
    have : T K = fun t => V K t + ((ρ ^ K : ℝ) : ℂ) • U K t := funext (hTV K)
    rw [this]
    refine (circleNorm_add_le hp.le (hVc K).stronglyMeasurable
      ((hUc _).const_smul _).stronglyMeasurable).trans ?_
    refine (add_le_add (hVn K) ((circleNorm_const_smul _ _ (hUc _).stronglyMeasurable).trans
      (mul_le_mul_right (hB K) _))).trans (le_of_eq ?_)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h3, ← add_mul, ← ENNReal.ofReal_add _ h3]
    · simp
    · linarith [pow_le_one₀ (n := K) h0 h1.le]
  rw [circleNorm_le_iff hp0 (continuous_conv (czKernel_abel he h0 h1).cont (czKernel_abel he h0 h1).bdd hf).stronglyMeasurable]
  refine fatou_rpow hp0 (fun K => (hTc K).stronglyMeasurable)
    (fun t => (hasSum_abel e h0 h1 hf t).tendsto_sum_nat) fun K => ?_
  exact (circleNorm_le_iff hp0 (hTc K).stronglyMeasurable).1 (hTn K)

end vector

end IntervalDecompositionExtrapolation
