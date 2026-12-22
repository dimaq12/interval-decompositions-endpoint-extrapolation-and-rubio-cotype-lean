import IntervalDecompositionExtrapolation.LineTransference
import IntervalDecompositionExtrapolation.KahaneKhintchine

/-!
# Necessary conditions for the vector-valued inequality of Rubio de Francia

If the inequality with an `ℓ^q` sum holds on `L^p(ℝ; X)`, then the Riesz projection is bounded on
`L^p(𝕋; X)`, and `X` has cotype `q`.
-/

open Finset MeasureTheory Filter
open scoped Real Topology ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### The inequality and cotype -/

section defs
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The vector-valued inequality of Rubio de Francia type with exponents `p`, `q` and constant `C`:
`‖(∑ᵢ ‖D_{Iᵢ} f‖ ^ q) ^ (1 / q)‖_p ≤ C ‖f‖_p` for all finite families of disjoint bounded intervals and all
functions `f` with a smooth compactly supported Fourier transform. -/
def RubioBound (p q : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      lineNorm p (fun x => (∑ i, ‖linePart (Set.Ico (a i) (b i)) g x‖ ^ q) ^ (1 / q)) ≤
        C * lineNorm p (linePart Set.univ g)

/-- The space satisfies the inequality of Rubio de Francia type with exponents `p` and `q`. -/
def HasRubio (p q : ℝ) : Prop := ∃ C : ℝ≥0, RubioBound X p q C

/-- Cotype `q`: `(∑ ‖x_j‖ ^ q) ^ (1 / q) ≤ C (𝔼 ‖∑ ε_j x_j‖ ^ 2) ^ (1 / 2)` for all finite families. -/
def HasCotype (q : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (N : ℕ) (x : Fin N → X), (∑ j, ‖x j‖ ^ q) ^ (1 / q) ≤ C * radNorm 2 x

end defs

section riesz
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p q : ℝ}

theorem RubioBound.single (_hp : 0 < p) (hq : 0 < q) {C : ℝ≥0} (h : RubioBound X p q C) (a b : ℝ) {g : ℝ → X}
    (hg1 : ContDiff ℝ (⊤ : ℕ∞) g) (hg2 : HasCompactSupport g) :
    lineNorm p (linePart (Set.Ico a b) g) ≤ C * lineNorm p (linePart Set.univ g) := by
  refine le_trans (le_of_eq ?_) (h 1 (fun _ => a) (fun _ => b)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) g hg1 hg2)
  obtain ⟨B, K, hg⟩ := exists_bddLip hg1 hg2
  have hc := hg.continuous_linePart a b
  refine eLpNorm_congr_norm_ae hc.aestronglyMeasurable (Continuous.aestronglyMeasurable
    ((continuous_finsetSum _ fun _ _ => hc.norm.rpow_const fun _ => Or.inr hq.le).rpow_const
      fun _ => Or.inr (by positivity))) (Eventually.of_forall fun x => ?_)
  simp only [univ_unique, sum_singleton]
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one, norm_norm]

variable [CompleteSpace X]

/-- **Necessity of the Riesz projection.**  If a Banach space satisfies the inequality of Rubio de Francia
type for some `1 < p < ∞` and `0 < q < ∞`, then the Riesz projection is bounded on `L^p(𝕋; X)`. -/
theorem HasRubio.rieszBounded (hp : 1 < p) (hq : 0 < q) (h : HasRubio X p q) : RieszBounded X p := by
  obtain ⟨C, hC⟩ := h
  have hp0 : 0 < p := by linarith
  refine ⟨C, fun S c => ?_⟩
  obtain ⟨M, hM⟩ := S.exists_le (α := ℤ)
  have e : S.filter (0 ≤ ·) = S ∩ Ico 0 (M + 1) := by
    ext n
    simp only [mem_filter, mem_inter, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2, Int.lt_add_one_iff.2 (hM n h.1)⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [e]
  have h1 := integral_window_rpow_pos hp
  set κ := ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) with hκ
  have h0 : κ ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 h1) ENNReal.ofReal_ne_top).ne'
  have ht : κ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have l1 := tendsto_lineNorm_bumpSum hp S c (J := Set.Ico (0 - 1 / 2 : ℝ) (M + 1 - 1 / 2)) (Ico 0 (M + 1))
    (fun n _ hI ξ hξ => by
      rw [mem_Ico] at hI
      rw [abs_lt] at hξ
      have a1 : (0 : ℝ) ≤ n := by exact_mod_cast hI.1
      have a2 : (n : ℝ) + 1 ≤ M + 1 := by exact_mod_cast hI.2
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
    (fun n _ hI ξ hξ hJ => hI (by
      rw [abs_lt] at hξ
      rw [mem_Ico]
      constructor
      · have : (0 : ℝ) < n + 1 := by linarith [hξ.2, hJ.1]
        have : 0 < n + 1 := by exact_mod_cast this
        omega
      · have : (n : ℝ) < M + 1 := by linarith [hξ.1, hJ.2]
        exact_mod_cast this))
  have l2 := tendsto_lineNorm_bumpSum hp S c (J := Set.univ) S (fun _ _ _ _ _ => Set.mem_univ _)
    fun _ hn hI => absurd hn hI
  rw [inter_self] at l2
  have h3 := le_of_tendsto_of_tendsto l1 (ENNReal.Tendsto.const_mul l2 (Or.inr (ENNReal.coe_ne_top (r := C))))
    (eventually_atTop.2 ⟨1, fun N hN => by
      simp only
      rw [mul_left_comm]
      gcongr
      exact hC.single hp0 hq _ _ (contDiff_bumpSum S c N) (hasCompactSupport_bumpSum S c hN)⟩)
  rw [mul_left_comm] at h3
  exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h3

end riesz

/-! ### The contraction principle -/

section contraction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem norm_convex_rpow_le {p : ℝ} (hp : 1 ≤ p) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β = 1) (y z : X) :
    ‖α • y + β • z‖ ^ p ≤ α * ‖y‖ ^ p + β * ‖z‖ ^ p := by
  have h1 : ‖α • y + β • z‖ ≤ α * ‖y‖ + β * ‖z‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 (by linarith)).trans ?_
  have := (convexOn_rpow hp).2 (Set.mem_Ici.2 (norm_nonneg y)) (Set.mem_Ici.2 (norm_nonneg z)) hα hβ h
  simpa only [smul_eq_mul] using this

/-- **The contraction principle** for real coefficients in `[-1, 1]`. -/
theorem contraction_real {n : ℕ} (x : Fin n → X) {p : ℝ} (hp : 1 ≤ p) (a : Fin n → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    signAvg (fun s => ‖∑ j, (sgn (s j) * a j) • x j‖ ^ p) ≤ signAvg (fun s => ‖∑ j, sgn (s j) • x j‖ ^ p) := by
  let φ : (Fin n → ℝ) → ℝ := fun v => signAvg fun s => ‖∑ j, (sgn (s j) * v j) • x j‖ ^ p
  have hflip : ∀ (v : Fin n → ℝ) (i : Fin n), φ (Function.update v i (-1)) = φ (Function.update v i 1) := by
    intro v i
    have h1 := signAvg_twist (fun k => decide (k ≠ i))
      fun s => ‖∑ j, (sgn (s j) * Function.update v i 1 j) • x j‖ ^ p
    refine Eq.trans ?_ h1
    simp only [φ]
    congr 1; funext s
    congr 2
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [sgn_beq, mul_assoc]
    congr 1
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hstep : ∀ (v : Fin n → ℝ) (i : Fin n) (t : ℝ), |t| ≤ 1 → φ (Function.update v i t) ≤ φ (Function.update v i 1) := by
    intro v i t ht
    have ht' := abs_le.1 ht
    have h1 : φ (Function.update v i t) ≤ signAvg fun s =>
        (1 + t) / 2 * ‖∑ j, (sgn (s j) * Function.update v i 1 j) • x j‖ ^ p +
          (1 - t) / 2 * ‖∑ j, (sgn (s j) * Function.update v i (-1) j) • x j‖ ^ p := by
      refine signAvg_mono fun s => ?_
      refine le_trans (le_of_eq ?_) (norm_convex_rpow_le hp (by linarith [ht'.1] : 0 ≤ (1 + t) / 2)
        (by linarith [ht'.2] : 0 ≤ (1 - t) / 2) (by ring) _ _)
      congr 2
      rw [smul_sum, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; ring
      · simp only [Function.update_of_ne hj]; ring
    refine h1.trans (le_of_eq ?_)
    rw [signAvg_add, signAvg_mul_left, signAvg_mul_left]
    change (1 + t) / 2 * φ (Function.update v i 1) + (1 - t) / 2 * φ (Function.update v i (-1)) = _
    rw [hflip]; ring
  have hall : ∀ T : Finset (Fin n), φ (fun j => if j ∈ T then a j else 1) ≤ φ fun _ => 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
        have e1 : (fun j => if j ∈ insert i T then a j else 1) =
            Function.update (fun j => if j ∈ T then a j else 1) i (a i) := by
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        have e2 : Function.update (fun j => if j ∈ T then a j else 1) i 1 = fun j => if j ∈ T then a j else 1 := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hi]
          · simp [hj]
        rw [e1]
        refine (hstep _ i (a i) (ha i)).trans ?_
        rw [e2]; exact ih
  have h1 := hall univ
  simpa [φ] using h1

/-- The contraction principle for complex coefficients, with the constant `2`. -/
theorem contraction_complex {n : ℕ} (x : Fin n → X) {p : ℝ} (hp : 1 ≤ p) (u : Fin n → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1) :
    signAvg (fun s => ‖∑ j, sgn (s j) • (u j • x j)‖ ^ p) ≤
      2 ^ p * signAvg (fun s => ‖∑ j, sgn (s j) • x j‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  set M := signAvg (fun s => ‖∑ j, sgn (s j) • x j‖ ^ p) with hM
  have h1 := contraction_real x hp (fun j => (u j).re) fun j => (Complex.abs_re_le_norm _).trans (hu j)
  have h2 := contraction_real x hp (fun j => (u j).im) fun j => (Complex.abs_im_le_norm _).trans (hu j)
  have h3 : ∀ s : Fin n → Bool, ‖∑ j, sgn (s j) • (u j • x j)‖ ^ p ≤ 2 ^ p *
      (1 / 2 * ‖∑ j, (sgn (s j) * (u j).re) • x j‖ ^ p + 1 / 2 * ‖∑ j, (sgn (s j) * (u j).im) • x j‖ ^ p) := by
    intro s
    set y := ∑ j, (sgn (s j) * (u j).re) • x j with hy
    set z := ∑ j, (sgn (s j) * (u j).im) • x j with hz
    have e1 : ∑ j, sgn (s j) • (u j • x j) = y + Complex.I • z := by
      rw [hy, hz, smul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← Complex.coe_smul, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      nth_rewrite 1 [← Complex.re_add_im (u j)]
      push_cast; ring
    have e2 : y + Complex.I • z = (2 : ℝ) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (Complex.I • z)) := by
      rw [← smul_add, smul_smul]; norm_num
    rw [e1, e2, norm_smul, Real.norm_of_nonneg (by norm_num), Real.mul_rpow (by norm_num) (norm_nonneg _)]
    gcongr
    refine (norm_convex_rpow_le hp (by norm_num) (by norm_num) (by norm_num) _ _).trans (le_of_eq ?_)
    rw [norm_smul Complex.I, Complex.norm_I, one_mul]
  refine (signAvg_mono h3).trans ?_
  rw [signAvg_mul_left, signAvg_add, signAvg_mul_left, signAvg_mul_left]
  have : (0 : ℝ) < 2 ^ p := by positivity
  nlinarith

end contraction

/-! ### Cotype -/

section cotype
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {p q : ℝ}

/-- The estimate for one choice of coefficients. -/
theorem RubioBound.coefficients (hp : 1 < p) (hq : 0 < q) {C : ℝ≥0} (h : RubioBound X p q C) {N : ℕ}
    (y : Fin N → X) :
    (∑ j, ‖y j‖ ^ q) ^ (p / q) * ∫ t, ‖window t‖ ^ p ≤
      C ^ p * ∫ t, ‖window t‖ ^ p * ‖∑ j : Fin N, expi (j * t) • y j‖ ^ p := by
  have hp0 : 0 < p := by linarith
  let c : ℤ → X := fun n => if hn : n.toNat < N then y ⟨n.toNat, hn⟩ else 0
  have hc : ∀ j : Fin N, c (j : ℕ) = y j := fun j => by simp [c]
  let S : Finset ℤ := Finset.image (fun j : Fin N => ((j : ℕ) : ℤ)) univ
  have hinj : Function.Injective fun j : Fin N => ((j : ℕ) : ℤ) := fun i j hij => by
    have h2 : ((i : ℕ) : ℤ) = ((j : ℕ) : ℤ) := hij
    exact Fin.ext (by exact_mod_cast h2)
  have h1 := h N (fun j => (j : ℝ) - 1 / 2) (fun j => (j : ℝ) + 1 / 2) (fun i j hij => by
    rw [Set.Ico_disjoint_Ico]
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : (i : ℕ) ≠ j) with h2 | h2
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h2
      exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _))
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h2
      exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _))) (bumpSum S c 1)
    (contDiff_bumpSum S c 1) (hasCompactSupport_bumpSum S c le_rfl)
  have e1 : ∀ (j : Fin N) t, linePart (Set.Ico ((j : ℝ) - 1 / 2) (j + 1 / 2)) (bumpSum S c 1) t =
      window t • (expi (j * t) • y j) := by
    intro j t
    rw [linePart_bumpSum S c le_rfl {((j : ℕ) : ℤ)} (fun n _ hI ξ hξ => by
        rw [mem_singleton] at hI; subst hI
        rw [abs_lt] at hξ
        push_cast at hξ
        exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      (fun n _ hI ξ hξ hJ => hI (by
        rw [abs_lt] at hξ
        rw [mem_singleton]
        have a1 : (n : ℝ) < (j : ℕ) + 1 := by linarith [hξ.1, hJ.2]
        have a2 : ((j : ℕ) : ℝ) < n + 1 := by linarith [hξ.2, hJ.1]
        have a3 : n < ((j : ℕ) : ℤ) + 1 := by exact_mod_cast a1
        have a4 : ((j : ℕ) : ℤ) < n + 1 := by exact_mod_cast a2
        omega))]
    have : S ∩ {((j : ℕ) : ℤ)} = {((j : ℕ) : ℤ)} := inter_eq_right.2
      (singleton_subset_iff.2 (mem_image_of_mem _ (mem_univ j)))
    rw [this, trigPoly, sum_singleton, hc]
    simp
  have e2 : ∀ t, linePart Set.univ (bumpSum S c 1) t = window t • ∑ j : Fin N, expi (j * t) • y j := by
    intro t
    rw [linePart_bumpSum S c le_rfl S (fun _ _ _ _ _ => Set.mem_univ _) fun _ hn hI => absurd hn hI, inter_self,
      trigPoly, sum_image fun i _ j _ hij => hinj hij]
    simp [hc]
  set A := (∑ j, ‖y j‖ ^ q) ^ (1 / q) with hA
  have hA0 : 0 ≤ A := by positivity
  have hs0 : 0 ≤ ∑ j, ‖y j‖ ^ q := by positivity
  have e3 : (fun t => (∑ j : Fin N, ‖linePart (Set.Ico ((j : ℝ) - 1 / 2) (j + 1 / 2)) (bumpSum S c 1) t‖ ^ q) ^ (1 / q)) =
      fun t => ‖window t‖ * A := by
    funext t
    have : ∀ j : Fin N, ‖linePart (Set.Ico ((j : ℝ) - 1 / 2) (j + 1 / 2)) (bumpSum S c 1) t‖ ^ q =
        ‖window t‖ ^ q * ‖y j‖ ^ q := fun j => by
      rw [e1, norm_smul, norm_smul, norm_expi, one_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp only [this]
    rw [← mul_sum, Real.mul_rpow (by positivity) hs0, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq.ne',
      Real.rpow_one]
  have e4 : linePart Set.univ (bumpSum S c 1) = fun t => window t • ∑ j : Fin N, expi (j * t) • y j := funext e2
  rw [e3, e4] at h1
  obtain ⟨W, hW, hw⟩ := window_decay
  have hF : Continuous fun t => ∑ j : Fin N, expi (j * t) • y j := by
    have := continuous_expi
    fun_prop
  have hFb : ∀ t, ‖∑ j : Fin N, expi (j * t) • y j‖ ≤ ∑ j, ‖y j‖ := fun t => by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_expi, one_mul]
  have m1 : MemLp (fun t => ‖window t‖ * A) (ENNReal.ofReal p) volume :=
    memLp_of_decay hp (continuous_window.norm.mul continuous_const).aestronglyMeasurable (C := W * A) fun t => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg hA0, ← mul_assoc]
      gcongr
      exact hw t
  have m2 : MemLp (fun t => window t • ∑ j : Fin N, expi (j * t) • y j) (ENNReal.ofReal p) volume :=
    memLp_of_decay hp (continuous_window.smul hF).aestronglyMeasurable (C := W * ∑ j, ‖y j‖) fun t => by
      rw [norm_smul, ← mul_assoc]
      exact mul_le_mul (hw t) (hFb t) (norm_nonneg _) hW
  rw [lineNorm, lineNorm, eLpNorm_eq_ofReal hp0 m1, eLpNorm_eq_ofReal hp0 m2, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := Real.rpow_le_rpow (by positivity) h1 hp0.le
  rw [Real.mul_rpow (NNReal.coe_nonneg C) (by positivity), ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at h2
  simp only [norm_mul, norm_norm, norm_smul, Real.norm_of_nonneg hA0,
    Real.mul_rpow (norm_nonneg _) hA0, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h2
  rw [integral_mul_const, mul_comm, hA, ← Real.rpow_mul hs0, one_div_mul_eq_div] at h2
  exact h2

/-- **Necessity of cotype.**  If a Banach space satisfies the inequality of Rubio de Francia type with exponents
`1 < p < ∞` and `0 < q < ∞`, then it has cotype `q`. -/
theorem HasRubio.hasCotype (hp : 1 < p) (hq : 0 < q) (h : HasRubio X p q) : HasCotype X q := by
  obtain ⟨C, hC⟩ := h
  have hp0 : 0 < p := by linarith
  have hκ := integral_window_rpow_pos hp
  set κ := ∫ t, ‖window t‖ ^ p with hκd
  refine ⟨2 * C * (8 ^ (1 / (2 : ℝ)) * (3 * p)), fun N x => ?_⟩
  set A := ∑ j, ‖x j‖ ^ q with hA
  have hA0 : 0 ≤ A := by positivity
  set M := signAvg (fun s : Fin N → Bool => ‖∑ j, sgn (s j) • x j‖ ^ p) with hM
  have hM0 : 0 ≤ M := signAvg_nonneg fun s => by positivity
  let H : (Fin N → Bool) → ℝ → ℝ := fun s t => ‖∑ j : Fin N, sgn (s j) • (expi (j * t) • x j)‖ ^ p
  have hHc : ∀ s, Continuous (H s) := fun s => by
    have h1 := continuous_expi
    exact (by fun_prop : Continuous fun t => ‖∑ j : Fin N, sgn (s j) • (expi (j * t) • x j)‖).rpow_const
      fun _ => Or.inr hp0.le
  have hHb : ∀ s t, ‖H s t‖ ≤ (∑ j, ‖x j‖) ^ p := fun s t => by
    simp only [H]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_smul, norm_smul, norm_expi, one_mul, Real.norm_eq_abs, abs_sgn, one_mul]
  have hint : ∀ s, Integrable fun t => ‖window t‖ ^ p * H s t := fun s =>
    (integrable_window_rpow hp).mul_bdd (hHc s).aestronglyMeasurable (Eventually.of_forall (hHb s))
  have h1 : ∀ s : Fin N → Bool, A ^ (p / q) * κ ≤ C ^ p * ∫ t, ‖window t‖ ^ p * H s t := by
    intro s
    have h2 := hC.coefficients hp hq fun j => sgn (s j) • x j
    have e1 : ∀ j, ‖sgn (s j) • x j‖ = ‖x j‖ := fun j => by
      rw [norm_smul, Real.norm_eq_abs, abs_sgn, one_mul]
    simp only [e1] at h2
    refine h2.trans (le_of_eq ?_)
    simp only [H, smul_comm (sgn _)]
  have h2 : A ^ (p / q) * κ ≤ C ^ p * (2 ^ p * M * κ) := by
    calc A ^ (p / q) * κ = signAvg fun _ : Fin N → Bool => A ^ (p / q) * κ := (signAvg_const _).symm
      _ ≤ signAvg fun s => C ^ p * ∫ t, ‖window t‖ ^ p * H s t := signAvg_mono h1
      _ = C ^ p * ∫ t, ‖window t‖ ^ p * signAvg fun s => H s t := by
          rw [signAvg_mul_left]
          congr 1
          simp only [signAvg]
          rw [← integral_finsetSum _ fun s _ => hint s, ← integral_div]
          congr 1; funext t
          rw [← mul_sum, mul_div_assoc]
      _ ≤ C ^ p * ∫ t, ‖window t‖ ^ p * (2 ^ p * M) := by
          have : (0 : ℝ) ≤ C ^ p := Real.rpow_nonneg (NNReal.coe_nonneg C) _
          gcongr ?_ * ?_
          refine integral_mono ?_ ((integrable_window_rpow hp).mul_const _) fun t => ?_
          · have e2 : (fun t => ‖window t‖ ^ p * signAvg fun s => H s t) =
                fun t => (∑ s, ‖window t‖ ^ p * H s t) / 2 ^ Fintype.card (Fin N) := by
              funext t; rw [signAvg, ← mul_sum, mul_div_assoc]
            rw [e2]
            exact (integrable_finsetSum _ fun s _ => hint s).div_const _
          · simp only
            gcongr
            exact contraction_complex x hp.le (fun j => expi (j * t)) fun j => (norm_expi _).le
      _ = _ := by rw [integral_mul_const]; ring
  have h3 : A ^ (p / q) ≤ C ^ p * (2 ^ p * M) := by
    refine le_of_mul_le_mul_right ?_ hκ
    linarith
  have h4 : A ^ (1 / q) ≤ C * (2 * M ^ (1 / p)) := by
    have h5 := Real.rpow_le_rpow (by positivity) h3 (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul hA0, show p / q * (1 / p) = 1 / q by field_simp, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hM0, ← Real.rpow_mul (NNReal.coe_nonneg C), ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one] at h5
  have h6 : M ^ (1 / p) ≤ 8 ^ (1 / (2 : ℝ)) * (3 * p) * radNorm 2 x := radNorm_le_second x hp.le
  calc A ^ (1 / q) ≤ C * (2 * M ^ (1 / p)) := h4
    _ ≤ C * (2 * (8 ^ (1 / (2 : ℝ)) * (3 * p) * radNorm 2 x)) := by gcongr
    _ = _ := by ring

end cotype

end IntervalDecompositionExtrapolation
