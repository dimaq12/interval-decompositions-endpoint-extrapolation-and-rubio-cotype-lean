import Mathlib

/-!
# Functions on the circle

The circle is modelled by the interval `(0, 1]`.  Fourier coefficients and convolutions of bounded
measurable functions with values in a Banach space, Young's inequality, Fejér kernels.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-- The normalised measure of the circle, carried by the interval `(0, 1]`. -/
noncomputable def circ : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure circ := by
  constructor
  simp [circ]

/-- The character `x ↦ exp (2 π i x)`. -/
noncomputable def expi (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

theorem norm_expi (x : ℝ) : ‖expi x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem expi_add (x y : ℝ) : expi (x + y) = expi x * expi y := by
  rw [expi, expi, expi, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expi_zero : expi 0 = 1 := by simp [expi]

theorem expi_neg_mul (x : ℝ) : expi (-x) * expi x = 1 := by
  rw [← expi_add, neg_add_cancel, expi_zero]

theorem expi_natCast_mul (k : ℕ) (x : ℝ) : expi (k * x) = expi x ^ k := by
  rw [expi, expi, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem expi_intCast (n : ℤ) : expi n = 1 := by
  rw [expi, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

theorem expi_add_intCast (x : ℝ) (n : ℤ) : expi (x + n) = expi x := by
  rw [expi_add, expi_intCast, mul_one]

theorem conj_expi (x : ℝ) : (starRingEnd ℂ) (expi x) = expi (-x) := by
  rw [expi, expi, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

@[fun_prop]
theorem continuous_expi : Continuous expi := by
  unfold expi
  fun_prop

theorem integral_expi_int (n : ℤ) : ∫ s, expi (n * s) ∂circ = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [expi_zero]
  · have hc : (2 * π * n * Complex.I : ℂ) ≠ 0 := by
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (n : ℂ) ≠ 0 := by exact_mod_cast h
      simp [*]
    have h1 : ∀ s : ℝ, expi (n * s) = Complex.exp ((2 * π * n * Complex.I) * s) := by
      intro s; rw [expi]; congr 1; push_cast; ring
    simp only [h1]
    rw [circ, ← intervalIntegral.integral_of_le zero_le_one, integral_exp_mul_complex hc]
    have h2 : Complex.exp (2 * π * n * Complex.I * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨n, by push_cast; ring⟩
    rw [h2]; simp

section vector
variable {X : Type*} [NormedAddCommGroup X]

/-- Bounded strongly measurable functions. -/
structure Bd (f : ℝ → X) : Prop where
  meas : StronglyMeasurable f
  bound : ∃ M : ℝ, ∀ t, ‖f t‖ ≤ M

theorem Bd.integrable {f : ℝ → X} (hf : Bd f) : Integrable f circ := by
  obtain ⟨M, hM⟩ := hf.bound
  exact Integrable.of_bound hf.meas.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

theorem Bd.add {f g : ℝ → X} (hf : Bd f) (hg : Bd g) : Bd fun t => f t + g t := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨M', hM'⟩ := hg.bound
  exact ⟨hf.meas.add hg.meas, M + M', fun t => (norm_add_le _ _).trans (add_le_add (hM t) (hM' t))⟩

theorem Bd.sub {f g : ℝ → X} (hf : Bd f) (hg : Bd g) : Bd fun t => f t - g t := by
  obtain ⟨M, hM⟩ := hf.bound
  obtain ⟨M', hM'⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas, M + M', fun t => (norm_sub_le _ _).trans (add_le_add (hM t) (hM' t))⟩

theorem Bd.sum {ι : Type*} {f : ι → ℝ → X} (s : Finset ι) (hf : ∀ i ∈ s, Bd (f i)) :
    Bd fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using stronglyMeasurable_const, 0, by simp⟩
  | insert i s hi ih =>
      simp only [sum_insert hi]
      exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Bd.indicator {f : ℝ → X} (hf : Bd f) {A : Set ℝ} (hA : MeasurableSet A) :
    Bd (A.indicator f) := by
  obtain ⟨M, hM⟩ := hf.bound
  exact ⟨hf.meas.indicator hA, M, fun t => (norm_indicator_le_norm_self _ _).trans (hM t)⟩

theorem bd_const (x : X) : Bd fun _ : ℝ => x := ⟨stronglyMeasurable_const, ‖x‖, fun _ => le_rfl⟩

/-- The norm in `L^p` of the circle, with values in `[0, ∞]`. -/
noncomputable def circleNorm (p : ℝ) (f : ℝ → X) : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) circ

theorem circleNorm_rpow {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : StronglyMeasurable f) :
    circleNorm p f ^ p = ∫⁻ t, ‖f t‖ₑ ^ p ∂circ := by
  rw [circleNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp) (by simp)
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one]

theorem circleNorm_le_iff {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : StronglyMeasurable f) {B : ℝ≥0∞} :
    circleNorm p f ≤ B ↔ ∫⁻ t, ‖f t‖ₑ ^ p ∂circ ≤ B ^ p := by
  rw [← circleNorm_rpow hp hf, ENNReal.rpow_le_rpow_iff hp]

theorem circleNorm_le_bound {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : StronglyMeasurable f) {M : ℝ≥0∞}
    (hM : ∀ t, ‖f t‖ₑ ≤ M) : circleNorm p f ≤ M := by
  rw [circleNorm_le_iff hp hf]
  refine (lintegral_mono fun t => ENNReal.rpow_le_rpow (hM t) hp.le).trans ?_
  simp

theorem Bd.exists_enorm {f : ℝ → X} (hf : Bd f) : ∃ M : ℝ≥0, ∀ t, ‖f t‖ₑ ≤ M := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨M.toNNReal, fun t => ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hM t)

theorem Bd.circleNorm_ne_top {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : Bd f) : circleNorm p f ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hf.exists_enorm
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (circleNorm_le_bound hp hf.meas hM)

theorem circleNorm_add_le {p : ℝ} (hp : 1 ≤ p) {f g : ℝ → X} (_ : StronglyMeasurable f)
    (_ : StronglyMeasurable g) :
    circleNorm p (fun t => f t + g t) ≤ circleNorm p f + circleNorm p g :=
  eLpNorm_add_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp)

theorem circleNorm_congr {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (hp : 0 < p) {f : ℝ → X} {g : ℝ → Y}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (h : ∀ t, ‖f t‖ = ‖g t‖) :
    circleNorm p f = circleNorm p g := by
  have h' : ∀ t, ‖f t‖ₑ = ‖g t‖ₑ := fun t => by rw [← ofReal_norm, ← ofReal_norm, h t]
  refine le_antisymm ?_ ?_
  · rw [circleNorm_le_iff hp hf, circleNorm_rpow hp hg]
    simp only [h']; exact le_rfl
  · rw [circleNorm_le_iff hp hg, circleNorm_rpow hp hf]
    simp only [h']; exact le_rfl

theorem circleNorm_mono {Y : Type*} [NormedAddCommGroup Y] {p : ℝ} (hp : 0 < p) {f : ℝ → X} {g : ℝ → Y}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) (h : ∀ t, ‖f t‖ ≤ ‖g t‖) :
    circleNorm p f ≤ circleNorm p g := by
  rw [circleNorm_le_iff hp hf, circleNorm_rpow hp hg]
  refine lintegral_mono fun t => ENNReal.rpow_le_rpow ?_ hp.le
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h t)

/-- Hölder's inequality on the circle for different exponents. -/
theorem circleNorm_mono_exponent {p r : ℝ} (h : p ≤ r) {f : ℝ → X} (_ : StronglyMeasurable f) :
    circleNorm p f ≤ circleNorm r f :=
  eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)

/-- Fatou's lemma for the norms of a pointwise convergent sequence. -/
theorem fatou_rpow {p : ℝ} (_hp : 0 < p) {F : ℕ → ℝ → X} {G : ℝ → X} (hF : ∀ K, StronglyMeasurable (F K))
    (h : ∀ t, Filter.Tendsto (fun K => F K t) Filter.atTop (nhds (G t))) {B : ℝ≥0∞}
    (hB : ∀ K, ∫⁻ t, ‖F K t‖ₑ ^ p ∂circ ≤ B) : ∫⁻ t, ‖G t‖ₑ ^ p ∂circ ≤ B := by
  have h1 : ∀ t, ‖G t‖ₑ ^ p = Filter.liminf (fun K => ‖F K t‖ₑ ^ p) Filter.atTop := fun t =>
    (((ENNReal.continuous_rpow_const).tendsto _).comp ((continuous_eNorm.tendsto _).comp (h t))).liminf_eq.symm
  simp only [h1]
  refine (lintegral_liminf_le fun K => (hF K).eNorm.pow_const p).trans ?_
  exact Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hB)

end vector

section algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The trigonometric polynomial with coefficients `c` and frequencies in `S`. -/
noncomputable def trigPoly (S : Finset ℤ) (c : ℤ → X) (t : ℝ) : X := ∑ n ∈ S, expi (n * t) • c n

@[fun_prop]
theorem continuous_trigPoly (S : Finset ℤ) (c : ℤ → X) : Continuous (trigPoly S c) := by
  unfold trigPoly
  have := continuous_expi
  fun_prop

theorem norm_trigPoly_le (S : Finset ℤ) (c : ℤ → X) (t : ℝ) : ‖trigPoly S c t‖ ≤ ∑ n ∈ S, ‖c n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_smul, norm_expi, one_mul]

theorem bd_trigPoly (S : Finset ℤ) (c : ℤ → X) : Bd (trigPoly S c) :=
  ⟨(continuous_trigPoly S c).stronglyMeasurable, _, norm_trigPoly_le S c⟩

theorem trigPoly_periodic (S : Finset ℤ) (c : ℤ → X) : Function.Periodic (trigPoly S c) 1 := by
  intro t
  refine sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, expi_add_intCast]

theorem Bd.expi_smul {f : ℝ → X} (hf : Bd f) (a : ℝ) : Bd fun t => expi (a * t) • f t := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨StronglyMeasurable.smul (by fun_prop : Continuous fun t : ℝ => expi (a * t)).stronglyMeasurable
    hf.meas, M, fun t => ?_⟩
  rw [norm_smul, norm_expi, one_mul]
  exact hM t

theorem Bd.const_smul {f : ℝ → X} (hf : Bd f) (a : ℂ) : Bd fun t => a • f t := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ⟨hf.meas.const_smul a, ‖a‖ * M, fun t => ?_⟩
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)

theorem circleNorm_expi_smul {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : Bd f) (a : ℝ) :
    circleNorm p (fun t => expi (a * t) • f t) = circleNorm p f :=
  circleNorm_congr hp (hf.expi_smul a).meas hf.meas fun t => by rw [norm_smul, norm_expi, one_mul]

theorem circleNorm_const_smul {p : ℝ} (f : ℝ → X) (a : ℂ) (_hf : StronglyMeasurable f) :
    circleNorm p (fun t => a • f t) ≤ ‖a‖ₑ * circleNorm p f :=
  eLpNorm_const_smul_le (c := a) (f := f)

/-- The Fourier coefficients. -/
noncomputable def coef (f : ℝ → X) (n : ℤ) : X := ∫ s, expi (-(n * s)) • f s ∂circ

theorem integrable_expi_smul {f : ℝ → X} (hf : Bd f) (a b : ℝ) :
    Integrable (fun s => expi (a * s + b) • f s) circ := by
  have := ((hf.expi_smul a).const_smul (expi b)).integrable
  refine this.congr (Filter.Eventually.of_forall fun s => ?_)
  change expi b • expi (a * s) • f s = expi (a * s + b) • f s
  rw [smul_smul, expi_add, mul_comm]

theorem integrable_coef {f : ℝ → X} (hf : Bd f) (n : ℤ) :
    Integrable (fun s => expi (-(n * s)) • f s) circ := by
  have := integrable_expi_smul hf (-n) 0
  simpa using this

theorem coef_add {f g : ℝ → X} (hf : Bd f) (hg : Bd g) (n : ℤ) :
    coef (fun t => f t + g t) n = coef f n + coef g n := by
  simp only [coef, smul_add]
  exact integral_add (integrable_coef hf n) (integrable_coef hg n)

theorem coef_expi_smul (f : ℝ → X) (a n : ℤ) :
    coef (fun t => expi (-(a * t)) • f t) n = coef f (n + a) := by
  simp only [coef, smul_smul, ← expi_add]
  congr 1; funext s; congr 2; push_cast; ring

theorem norm_coef_le {f : ℝ → X} (n : ℤ) : ‖coef f n‖ₑ ≤ ∫⁻ s, ‖f s‖ₑ ∂circ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun s => ?_)
  rw [← ofReal_norm, norm_smul, norm_expi, one_mul, ofReal_norm]

variable [CompleteSpace X]

theorem coef_trigPoly (S : Finset ℤ) (c : ℤ → X) (n : ℤ) :
    coef (trigPoly S c) n = if n ∈ S then c n else 0 := by
  have h1 : ∀ s, expi (-(n * s)) • trigPoly S c s = ∑ m ∈ S, expi ((m - n : ℤ) * s) • c m := by
    intro s
    rw [trigPoly, smul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [smul_smul, ← expi_add]; congr 2; push_cast; ring
  simp only [coef, h1]
  rw [integral_finsetSum]
  · have h2 : ∀ m ∈ S, ∫ s, expi ((m - n : ℤ) * s) • c m ∂circ = if m = n then c m else 0 := by
      intro m _
      rw [integral_smul_const, integral_expi_int]
      by_cases h : m = n
      · simp [h]
      · simp [h, sub_eq_zero]
    rw [sum_congr rfl h2]
    simp
  · intro m _
    have := (bd_const (c m)).expi_smul ((m - n : ℤ) : ℝ)
    exact this.integrable

/-! ### Convolutions -/

/-- The convolution of a kernel `κ` on the circle with `f`. -/
noncomputable def conv (κ : ℝ → ℂ) (f : ℝ → X) (t : ℝ) : X := ∫ s, κ (t - s) • f s ∂circ

omit [CompleteSpace X] in
theorem integrable_conv {κ : ℝ → ℂ} (hκ : Continuous κ) (hb : ∃ M, ∀ x, ‖κ x‖ ≤ M) {f : ℝ → X} (hf : Bd f)
    (t : ℝ) : Integrable (fun s => κ (t - s) • f s) circ := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨M', hM'⟩ := hf.bound
  have : Bd fun s => κ (t - s) • f s := by
    refine ⟨StronglyMeasurable.smul (by fun_prop : Continuous fun s => κ (t - s)).stronglyMeasurable
      hf.meas, M * M', fun s => ?_⟩
    rw [norm_smul]
    exact mul_le_mul (hM _) (hM' s) (norm_nonneg _) ((norm_nonneg _).trans (hM (t - s)))
  exact this.integrable

omit [CompleteSpace X] in
theorem conv_add {κ : ℝ → ℂ} (hκ : Continuous κ) (hb : ∃ M, ∀ x, ‖κ x‖ ≤ M) {f g : ℝ → X} (hf : Bd f)
    (hg : Bd g) (t : ℝ) : conv κ (fun s => f s + g s) t = conv κ f t + conv κ g t := by
  simp only [conv, smul_add]
  exact integral_add (integrable_conv hκ hb hf t) (integrable_conv hκ hb hg t)

omit [CompleteSpace X] in
theorem conv_sum {κ : ℝ → ℂ} (hκ : Continuous κ) (hb : ∃ M, ∀ x, ‖κ x‖ ≤ M) {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → X} (hf : ∀ i ∈ s, Bd (f i)) (t : ℝ) :
    conv κ (fun u => ∑ i ∈ s, f i u) t = ∑ i ∈ s, conv κ (f i) t := by
  simp only [conv, smul_sum]
  exact integral_finsetSum _ fun i hi => integrable_conv hκ hb (hf i hi) t

omit [CompleteSpace X] in
theorem continuous_conv {κ : ℝ → ℂ} (hκ : Continuous κ) (hb : ∃ M, ∀ x, ‖κ x‖ ≤ M) {f : ℝ → X}
    (hf : Bd f) : Continuous (conv κ f) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨M', hM'⟩ := hf.bound
  refine continuous_of_dominated (bound := fun _ => M * M')
    (fun t => (integrable_conv hκ ⟨M, hM⟩ hf t).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun s => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun s => by fun_prop)
  rw [norm_smul]
  exact mul_le_mul (hM _) (hM' s) (norm_nonneg _) ((norm_nonneg _).trans (hM (t - s)))

theorem conv_trigPoly (S : Finset ℤ) (k : ℤ → ℂ) {f : ℝ → X} (hf : Bd f) (t : ℝ) :
    conv (trigPoly S k) f t = trigPoly S (fun n => k n • coef f n) t := by
  have h1 : ∀ s, trigPoly S k (t - s) • f s =
      ∑ n ∈ S, (expi (n * t) * k n) • (expi (-(n * s)) • f s) := by
    intro s
    rw [trigPoly, sum_smul]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_smul, smul_eq_mul, mul_sub, sub_eq_add_neg, expi_add]
    congr 1; ring
  simp only [conv, h1]
  have hi : ∀ n ∈ S, Integrable (fun s => (expi (n * t) * k n) • (expi (-(n * s)) • f s)) circ :=
    fun n _ => (integrable_coef hf n).smul _
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_smul, ← smul_smul]
  rfl

end algebra

/-! ### Periodic functions -/

theorem lintegral_period {G : ℝ → ℝ≥0∞} (hper : Function.Periodic G 1) (a : ℝ) :
    ∫⁻ x in Set.Ioc a (a + 1), G x = ∫⁻ x, G x ∂circ := by
  have h1 := isAddFundamentalDomain_Ioc one_pos a (volume : Measure ℝ)
  have h2 := isAddFundamentalDomain_Ioc one_pos 0 (volume : Measure ℝ)
  rw [zero_add] at h2
  refine h1.setLIntegral_eq h2 G ?_
  rintro ⟨g, hg⟩ x
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hg
  change G (n • (1 : ℝ) + x) = G x
  rw [add_comm]
  exact hper.zsmul n x

theorem lintegral_circ_sub_right {G : ℝ → ℝ≥0∞} (hper : Function.Periodic G 1) (s : ℝ) :
    ∫⁻ t, G (t - s) ∂circ = ∫⁻ x, G x ∂circ := by
  rw [← lintegral_period hper (-s)]
  have h := (measurePreserving_sub_right volume s).setLIntegral_comp_preimage_emb
    (measurableEmbedding_subRight s) G (Set.Ioc (-s) (-s + 1))
  rw [← h, circ]
  congr 2
  ext t
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lintegral_circ_sub_left {G : ℝ → ℝ≥0∞} (hper : Function.Periodic G 1) (t : ℝ) :
    ∫⁻ s, G (t - s) ∂circ = ∫⁻ x, G x ∂circ := by
  have hemb : MeasurableEmbedding fun s : ℝ => t - s := (Homeomorph.subLeft t).measurableEmbedding
  have h := (volume.measurePreserving_sub_left t).setLIntegral_comp_preimage_emb hemb G (Set.Ico (t - 1) t)
  have h3 : (fun s : ℝ => t - s) ⁻¹' Set.Ico (t - 1) t = Set.Ioc 0 1 := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h3] at h
  rw [circ, h, setLIntegral_congr Ico_ae_eq_Ioc, ← circ]
  have := lintegral_period hper (t - 1)
  rwa [sub_add_cancel] at this

/-- Hölder's inequality with a weight. -/
theorem lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 < p)
    {w g : α → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g) :
    (∫⁻ x, w x * g x ∂μ) ^ p ≤ (∫⁻ x, w x ∂μ) ^ (p - 1) * ∫⁻ x, w x * g x ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hc : (Real.conjExponent p).HolderConjugate p := (Real.HolderConjugate.conjExponent hp).symm
  set p' := Real.conjExponent p with hp'
  have hp'0 : 0 < p' := hc.pos
  have hs : 1 / p' + 1 / p = 1 := by simpa [one_div] using hc.inv_add_inv_eq_one
  have h1 : ∀ x, w x * g x = w x ^ (1 / p') * (w x ^ (1 / p) * g x) := by
    intro x
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), hs, ENNReal.rpow_one]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hc (f := fun x => w x ^ (1 / p'))
    (g := fun x => w x ^ (1 / p) * g x) (hw.pow_const _).aemeasurable ((hw.pow_const _).mul hg).aemeasurable
  simp only [Pi.mul_apply, ← h1] at h2
  have h3 : ∀ x, (w x ^ (1 / p')) ^ p' = w x := fun x => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp'0.ne', ENNReal.rpow_one]
  have h4 : ∀ x, (w x ^ (1 / p) * g x) ^ p = w x * g x ^ p := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  simp only [h3, h4] at h2
  refine (ENNReal.rpow_le_rpow h2 hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  congr 2
  have : 1 / p' = 1 - 1 / p := by linarith
  rw [this]; field_simp

/-- Young's inequality for a continuous periodic kernel. -/
theorem young {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ} (hp : 1 < p) {κ : ℝ → ℂ}
    (hκ : Continuous κ) (hper : Function.Periodic κ 1) (hb : ∃ M, ∀ x, ‖κ x‖ ≤ M) {f : ℝ → X} (hf : Bd f)
    {K : ℝ≥0∞} (hK : ∫⁻ x, ‖κ x‖ₑ ∂circ ≤ K) : circleNorm p (conv κ f) ≤ K * circleNorm p f := by
  have hp0 : 0 < p := by linarith
  have hperG : Function.Periodic (fun x => ‖κ x‖ₑ) 1 := fun x => by simp only [hper x]
  rw [circleNorm_le_iff hp0 (continuous_conv hκ hb hf).stronglyMeasurable,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le, circleNorm_rpow hp0 hf.meas]
  have hfm : Measurable fun s => ‖f s‖ₑ := hf.meas.eNorm
  have h1 : ∀ t, ‖conv κ f t‖ₑ ^ p ≤ K ^ (p - 1) * ∫⁻ s, ‖κ (t - s)‖ₑ * ‖f s‖ₑ ^ p ∂circ := by
    intro t
    have h2 : ‖conv κ f t‖ₑ ≤ ∫⁻ s, ‖κ (t - s)‖ₑ * ‖f s‖ₑ ∂circ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      simp only [eNorm_smul]
    refine (ENNReal.rpow_le_rpow h2 hp0.le).trans ((lintegral_mul_rpow_le _ hp
      (by fun_prop : Continuous fun s => κ (t - s)).measurable.eNorm hfm).trans ?_)
    gcongr
    exact (lintegral_circ_sub_left hperG t).le.trans hK
  refine (lintegral_mono h1).trans ?_
  have hm : Measurable fun z : ℝ × ℝ => ‖κ (z.1 - z.2)‖ₑ * ‖f z.2‖ₑ ^ p :=
    (by fun_prop : Continuous fun z : ℝ × ℝ => κ (z.1 - z.2)).measurable.eNorm.mul
      ((hfm.comp measurable_snd).pow_const p)
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right hm),
    lintegral_lintegral_swap hm.aemeasurable]
  have h3 : ∀ s, ∫⁻ t, ‖κ (t - s)‖ₑ * ‖f s‖ₑ ^ p ∂circ ≤ K * ‖f s‖ₑ ^ p := by
    intro s
    rw [lintegral_mul_const _ (by fun_prop : Continuous fun t => κ (t - s)).measurable.eNorm]
    gcongr
    exact (lintegral_circ_sub_right hperG s).le.trans hK
  refine (mul_le_mul_right (lintegral_mono h3) _).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ (hfm.pow_const p), ← mul_assoc]
  congr 1
  nth_rewrite 2 [← ENNReal.rpow_one K]
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
  congr 1; ring

/-! ### Fejér kernels -/

/-- The triangular coefficients `max (0, 1 - |n| / M)`. -/
noncomputable def tri (M : ℕ) (n : ℤ) : ℝ := max 0 (1 - |(n : ℝ)| / M)

theorem tri_zero {M : ℕ} : tri M 0 = 1 := by simp [tri]

theorem tri_eq_zero {M : ℕ} (hM : 0 < M) {n : ℤ} (h : (M : ℤ) ≤ |n|) : tri M n = 0 := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (M : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h
  rw [tri, max_eq_left]
  rw [sub_nonpos, le_div_iff₀ h1]; linarith

theorem tri_of_le {M : ℕ} (hM : 0 < M) {n : ℤ} (h : |n| ≤ (M : ℤ)) : tri M n = 1 - |(n : ℝ)| / M := by
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : |(n : ℝ)| ≤ M := by exact_mod_cast h
  rw [tri, max_eq_right]
  rw [sub_nonneg, div_le_iff₀ h1]; linarith

/-- The Fejér kernel. -/
noncomputable def fejer (M : ℕ) : ℝ → ℂ := trigPoly (Icc (-M : ℤ) M) fun n => (tri M n : ℂ)

theorem card_diff (M : ℕ) (d : ℤ) (_hd : |d| ≤ M) :
    #{z ∈ range M ×ˢ range M | (z.1 : ℤ) - z.2 = d} = M - d.natAbs := by
  rw [← card_range (M - d.natAbs)]
  refine card_nbij' (fun z => min z.1 z.2) (fun m => (m + d.toNat, m + (-d).toNat)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at h ⊢
    omega
  · intro m h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq, coe_range, Set.mem_Iio] at h ⊢
    omega
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h
    simp only [Prod.mk.injEq]
    omega
  · intro m h
    simp only [coe_range, Set.mem_Iio] at h
    simp only
    omega

theorem fejer_eq (M : ℕ) (hM : 0 < M) (t : ℝ) :
    fejer M t = (((M : ℝ)⁻¹ * ‖∑ k ∈ range M, expi (k * t)‖ ^ 2 : ℝ) : ℂ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ((‖∑ k ∈ range M, expi (k * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ z ∈ range M ×ˢ range M, expi (((z.1 : ℤ) - z.2 : ℤ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, ← sum_product']
    refine sum_congr rfl fun z _ => ?_
    rw [conj_expi, ← expi_add]; congr 1; push_cast; ring
  have h2 : ∑ z ∈ range M ×ˢ range M, expi (((z.1 : ℤ) - z.2 : ℤ) * t) =
      ∑ d ∈ Icc (-M : ℤ) M, ((M - d.natAbs : ℕ) : ℂ) * expi (d * t) := by
    rw [← sum_fiberwise_of_maps_to (t := Icc (-M : ℤ) M) (g := fun z : ℕ × ℕ => (z.1 : ℤ) - z.2)]
    · refine sum_congr rfl fun d hd => ?_
      rw [sum_congr rfl (g := fun _ => expi (d * t))
        (fun z hz => by rw [(mem_filter.1 hz).2]), sum_const, nsmul_eq_mul,
        card_diff M d (abs_le.2 (mem_Icc.1 hd))]
    · rintro ⟨a, b⟩ h
      simp only [mem_product, mem_range, mem_Icc] at h ⊢
      omega
  rw [Complex.ofReal_mul, h1, h2, mul_sum, fejer, trigPoly]
  refine sum_congr rfl fun d hd => ?_
  have hd' : |d| ≤ (M : ℤ) := abs_le.2 (mem_Icc.1 hd)
  rw [tri_of_le hM hd', smul_eq_mul]
  have h3 : ((M - d.natAbs : ℕ) : ℝ) = M - |(d : ℝ)| := by
    have hd2 := mem_Icc.1 hd
    rw [Nat.cast_sub (by omega), Nat.cast_natAbs]; push_cast; rfl
  have h4 : ((M - d.natAbs : ℕ) : ℂ) = ((M - |(d : ℝ)| : ℝ) : ℂ) := by rw [← h3]; push_cast; rfl
  rw [h4, mul_comm (expi _), ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

theorem lintegral_fejer (M : ℕ) (hM : 0 < M) : ∫⁻ t, ‖fejer M t‖ₑ ∂circ = 1 := by
  set F : ℝ → ℝ := fun t => (M : ℝ)⁻¹ * ‖∑ k ∈ range M, expi (k * t)‖ ^ 2 with hF
  have h0 : ∀ t, 0 ≤ F t := fun t => by positivity
  have hc : Continuous F := by fun_prop
  have hi : Integrable F circ := hc.integrableOn_Ioc
  have h1 : ∀ t, ‖fejer M t‖ₑ = ENNReal.ofReal (F t) := fun t => by
    rw [fejer_eq M hM, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h0 t)]
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall h0)]
  have h2 : ((∫ t, F t ∂circ : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    have h3 : ∀ t, ((F t : ℝ) : ℂ) = expi (-((0 : ℤ) * t)) • fejer M t := fun t => by
      rw [fejer_eq M hM]; simp [expi_zero, hF]
    simp only [h3]
    have := coef_trigPoly (Icc (-M : ℤ) M) (fun n => (tri M n : ℂ)) 0
    rw [coef] at this
    rw [fejer, this]
    simp [tri_zero]
  have h4 : ∫ t, F t ∂circ = 1 := by exact_mod_cast h2
  rw [h4, ENNReal.ofReal_one]

theorem exists_norm_trigPoly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (S : Finset ℤ) (c : ℤ → X) :
    ∃ M, ∀ x, ‖trigPoly S c x‖ ≤ M := ⟨_, norm_trigPoly_le S c⟩

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The part of a function with frequencies in `I`. -/
noncomputable def part (I : Finset ℤ) (f : ℝ → X) : ℝ → X := trigPoly I (coef f)

theorem trigPoly_congr {S : Finset ℤ} {c d : ℤ → X} (h : ∀ n ∈ S, c n = d n) :
    trigPoly S c = trigPoly S d := by
  funext t; exact sum_congr rfl fun n hn => by rw [h n hn]

theorem trigPoly_subset {S T : Finset ℤ} (hST : S ⊆ T) {c : ℤ → X} (h : ∀ n ∈ T, n ∉ S → c n = 0) :
    trigPoly S c = trigPoly T c := by
  funext t
  exact sum_subset hST fun n hn hnS => by rw [h n hn hnS, smul_zero]

theorem part_add {f g : ℝ → X} (hf : Bd f) (hg : Bd g) (I : Finset ℤ) (t : ℝ) :
    part I (fun s => f s + g s) t = part I f t + part I g t := by
  simp only [part, trigPoly, coef_add hf hg, smul_add, sum_add_distrib]

theorem bd_part (I : Finset ℤ) (f : ℝ → X) : Bd (part I f) := bd_trigPoly _ _

variable [CompleteSpace X]

theorem part_trigPoly (I S : Finset ℤ) (c : ℤ → X) : part I (trigPoly S c) = trigPoly (S ∩ I) c := by
  funext t
  simp only [part, trigPoly, coef_trigPoly, smul_ite, smul_zero]
  rw [← sum_filter]
  congr 1; ext n; simp [and_comm]

/-- **Reproducing polynomials.**  Every bounded function can be replaced by a trigonometric polynomial
with the same coefficients on `[-M, M]` and with at most three times the norm. -/
theorem exists_reproducing {p : ℝ} (hp : 1 < p) {f : ℝ → X} (hf : Bd f) (M : ℕ) (hM : 0 < M) :
    ∃ (S : Finset ℤ) (c : ℤ → X), (∀ I ⊆ Icc (-M : ℤ) M, trigPoly (S ∩ I) c = part I f) ∧
      circleNorm p (trigPoly S c) ≤ 3 * circleNorm p f := by
  have hp0 : 0 < p := by linarith
  have h2M : 0 < 2 * M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set S := Icc (-(2 * M : ℕ) : ℤ) (2 * M : ℕ) with hS
  set c : ℤ → X := fun n => ((2 * tri (2 * M) n - tri M n : ℝ) : ℂ) • coef f n with hc
  have hsub : Icc (-M : ℤ) M ⊆ S := by
    intro n hn; simp only [hS, mem_Icc] at hn ⊢; push_cast; omega
  refine ⟨S, c, fun I hI => ?_, ?_⟩
  · rw [inter_eq_right.2 (hI.trans hsub)]
    refine trigPoly_congr fun n hn => ?_
    have h1 := abs_le.2 (mem_Icc.1 (hI hn))
    simp only [hc]
    rw [tri_of_le hM h1, tri_of_le h2M (by push_cast; omega)]
    have : 2 * (1 - |(n : ℝ)| / (2 * M : ℕ)) - (1 - |(n : ℝ)| / M) = 1 := by
      push_cast; field_simp; ring
    rw [this, Complex.ofReal_one, one_smul]
  · have h1 : trigPoly S c = fun t => (2 : ℂ) • conv (fejer (2 * M)) f t + (-1 : ℂ) • conv (fejer M) f t := by
      funext t
      rw [fejer, fejer, conv_trigPoly _ _ hf, conv_trigPoly _ _ hf,
        trigPoly_subset (S := Icc (-M : ℤ) M) hsub]
      · simp only [trigPoly, smul_sum, ← sum_add_distrib, ← hS]
        refine sum_congr rfl fun n _ => ?_
        simp only [hc, smul_smul, ← add_smul]
        congr 1; push_cast; ring
      · intro n _ hn
        rw [tri_eq_zero hM, Complex.ofReal_zero, zero_smul]
        by_contra h
        exact hn (mem_Icc.2 (abs_le.1 (by omega)))
    have hF : ∀ N : ℕ, 0 < N → circleNorm p (conv (fejer N) f) ≤ circleNorm p f := fun N hN => by
      have := young hp (continuous_trigPoly _ _) (trigPoly_periodic _ _) (exists_norm_trigPoly _ _) hf
        (lintegral_fejer N hN).le
      rwa [one_mul] at this
    have hm : ∀ N : ℕ, StronglyMeasurable (conv (fejer N) f) := fun N =>
      (continuous_conv (continuous_trigPoly _ _) (exists_norm_trigPoly _ _) hf).stronglyMeasurable
    rw [h1]
    refine (circleNorm_add_le hp.le ((hm _).const_smul _) ((hm _).const_smul _)).trans ?_
    refine (add_le_add (circleNorm_const_smul _ _ (hm _)) (circleNorm_const_smul _ _ (hm _))).trans ?_
    have e1 : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm]; simp
    have e2 : ‖(-1 : ℂ)‖ₑ = 1 := by rw [← ofReal_norm]; simp
    rw [e1, e2, one_mul]
    calc _ ≤ 2 * circleNorm p f + circleNorm p f :=
          add_le_add (mul_le_mul_right (hF _ h2M) _) (hF _ hM)
      _ = 3 * circleNorm p f := by ring

end vector

end IntervalDecompositionExtrapolation
