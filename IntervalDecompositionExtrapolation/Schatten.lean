import IntervalDecompositionExtrapolation.Rubio

/-!
# Schatten classes

The Schatten class `S^t(H)`, `1 ≤ t < ∞`, of a complex Hilbert space `H` as a Banach space.  Its norm is
defined by the variational formula
`‖A‖_t = sup (∑ᵢ |⟨fᵢ, A eᵢ⟩| ^ t) ^ (1 / t)`
over all finite orthonormal families `(eᵢ)`, `(fᵢ)`.  For operators of finite rank it is computed in terms of
a singular value decomposition.  If `H` is infinite-dimensional, then `S^t(H)` has no cotype `q < t`, and
therefore it does not satisfy the inequality of Rubio de Francia type with an exponent `q < t`.
-/

open Finset Filter
open scoped Topology ENNReal NNReal InnerProductSpace

namespace IntervalDecompositionExtrapolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The numbers `⟨fᵢ, A eᵢ⟩`. -/
noncomputable def diagEntries {N : ℕ} (e f : Fin N → H) (A : H →L[ℂ] H) (i : Fin N) : ℂ := ⟪f i, A (e i)⟫_ℂ

/-- The Schatten norm with values in `[0, ∞]`. -/
noncomputable def schattenENorm (t : ℝ) (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (e : Fin N → H) (f : Fin N → H) (_ : Orthonormal ℂ e) (_ : Orthonormal ℂ f),
    (∑ i, ‖diagEntries e f A i‖ₑ ^ t) ^ (1 / t)

theorem le_schattenENorm (t : ℝ) (A : H →L[ℂ] H) {N : ℕ} {e f : Fin N → H} (he : Orthonormal ℂ e)
    (hf : Orthonormal ℂ f) : (∑ i, ‖diagEntries e f A i‖ₑ ^ t) ^ (1 / t) ≤ schattenENorm t A :=
  le_iSup_of_le N (le_iSup_of_le e (le_iSup_of_le f (le_iSup_of_le he (le_iSup_of_le hf le_rfl))))

theorem schattenENorm_le {t : ℝ} {A : H →L[ℂ] H} {B : ℝ≥0∞} (h : ∀ (N : ℕ) (e f : Fin N → H), Orthonormal ℂ e →
    Orthonormal ℂ f → (∑ i, ‖diagEntries e f A i‖ₑ ^ t) ^ (1 / t) ≤ B) : schattenENorm t A ≤ B :=
  iSup_le fun N => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => h N e f he hf

theorem schattenENorm_zero {t : ℝ} (ht : 0 < t) : schattenENorm t (0 : H →L[ℂ] H) = 0 := by
  refine le_antisymm (schattenENorm_le fun N e f _ _ => ?_) zero_le
  simp [diagEntries, ENNReal.zero_rpow_of_pos ht, ht]

theorem schattenENorm_add_le {t : ℝ} (ht : 1 ≤ t) (A B : H →L[ℂ] H) :
    schattenENorm t (A + B) ≤ schattenENorm t A + schattenENorm t B := by
  refine schattenENorm_le fun N e f he hf => ?_
  calc (∑ i, ‖diagEntries e f (A + B) i‖ₑ ^ t) ^ (1 / t)
      ≤ (∑ i, (‖diagEntries e f A i‖ₑ + ‖diagEntries e f B i‖ₑ) ^ t) ^ (1 / t) := by
        gcongr with i
        simp only [diagEntries, ContinuousLinearMap.add_apply, inner_add_right]
        exact eNorm_add_le _ _
    _ ≤ _ := (ENNReal.Lp_add_le _ _ _ ht).trans (add_le_add (le_schattenENorm t A he hf) (le_schattenENorm t B he hf))

theorem schattenENorm_smul {t : ℝ} (ht : 0 < t) (c : ℂ) (A : H →L[ℂ] H) :
    schattenENorm t (c • A) = ‖c‖ₑ * schattenENorm t A := by
  have h1 : ∀ (c : ℂ) (A : H →L[ℂ] H), schattenENorm t (c • A) ≤ ‖c‖ₑ * schattenENorm t A := by
    intro c A
    refine schattenENorm_le fun N e f he hf => ?_
    have e1 : ∀ i, ‖diagEntries e f (c • A) i‖ₑ ^ t = ‖c‖ₑ ^ t * ‖diagEntries e f A i‖ₑ ^ t := fun i => by
      simp only [diagEntries, ContinuousLinearMap.smul_apply, inner_smul_right]
      rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ht.le]
    simp only [e1]
    rw [← mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel ht.ne',
      ENNReal.rpow_one]
    gcongr
    exact le_schattenENorm t A he hf
  refine le_antisymm (h1 c A) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h2 := h1 c⁻¹ (c • A)
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    calc ‖c‖ₑ * schattenENorm t A ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * schattenENorm t (c • A)) := by gcongr
      _ = schattenENorm t (c • A) := by
          rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hc, eNorm_one, one_mul]

/-- The operator norm is at most the Schatten norm. -/
theorem enorm_le_schattenENorm {t : ℝ} (ht : 0 < t) (A : H →L[ℂ] H) : ‖A‖ₑ ≤ schattenENorm t A := by
  by_cases hB : schattenENorm t A = ⊤
  · rw [hB]; exact le_top
  rw [← ENNReal.ofReal_toReal hB, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne (A x) 0 with hAx | hAx
  · rw [hAx, norm_zero]; positivity
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hAx' : ‖A x‖ ≠ 0 := norm_ne_zero_iff.2 hAx
  have h1 := le_schattenENorm t A (N := 1) (e := fun _ => ((‖x‖⁻¹ : ℝ) : ℂ) • x) (f := fun _ => ((‖A x‖⁻¹ : ℝ) : ℂ) • A x)
    ⟨fun _ => by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx'],
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    ⟨fun _ => by rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hAx'],
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  simp only [univ_unique, sum_singleton] at h1
  rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one, ← ofReal_norm] at h1
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hB).1 h1
  have h3 : ‖diagEntries (fun _ : Fin 1 => ((‖x‖⁻¹ : ℝ) : ℂ) • x) (fun _ => ((‖A x‖⁻¹ : ℝ) : ℂ) • A x) A default‖ =
      ‖A x‖ / ‖x‖ := by
    simp only [diagEntries, map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [norm_mul, norm_mul, Complex.conj_ofReal, Complex.norm_real, Complex.norm_real, norm_pow]
    simp only [norm_inv, norm_norm, RCLike.norm_ofReal, abs_norm]
    field_simp
  rw [h3, div_le_iff₀ (by positivity)] at h2
  exact h2

/-! ### The Banach space `S^t(H)` -/

/-- The operators with finite Schatten norm. -/
noncomputable def schattenSubmodule (t : ℝ) (ht : 1 ≤ t) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {A | schattenENorm t A ≠ ⊤}
  zero_mem' := by simp [schattenENorm_zero (show 0 < t by linarith)]
  add_mem' := fun {A B} hA hB => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA, hB⟩) (schattenENorm_add_le ht A B)
  smul_mem' := fun c A hA => by
    simp only [Set.mem_ofPred_eq, schattenENorm_smul (show 0 < t by linarith)]
    exact ENNReal.mul_ne_top eNorm_ne_top hA

/-- The Schatten class `S^t(H)`, `1 ≤ t < ∞`. -/
def SchattenClass (t : ℝ) (ht : 1 ≤ t) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  schattenSubmodule t ht H

namespace SchattenClass
variable {t : ℝ} {ht : 1 ≤ t}

noncomputable instance : AddCommGroup (SchattenClass t ht H) := inferInstanceAs (AddCommGroup (schattenSubmodule t ht H))
noncomputable instance : Module ℂ (SchattenClass t ht H) := inferInstanceAs (Module ℂ (schattenSubmodule t ht H))

/-- The operator that belongs to an element of the Schatten class. -/
def op (A : SchattenClass t ht H) : H →L[ℂ] H := A.1

theorem op_ne_top (A : SchattenClass t ht H) : schattenENorm t A.op ≠ ⊤ := A.2
theorem op_add (A B : SchattenClass t ht H) : (A + B).op = A.op + B.op := rfl
theorem op_sub (A B : SchattenClass t ht H) : (A - B).op = A.op - B.op := rfl
theorem op_smul (c : ℂ) (A : SchattenClass t ht H) : (c • A).op = c • A.op := rfl
theorem op_zero : (0 : SchattenClass t ht H).op = 0 := rfl
theorem op_injective : Function.Injective (op : SchattenClass t ht H → H →L[ℂ] H) := Subtype.val_injective

noncomputable instance : Norm (SchattenClass t ht H) := ⟨fun A => (schattenENorm t A.op).toReal⟩

theorem norm_def (A : SchattenClass t ht H) : ‖A‖ = (schattenENorm t A.op).toReal := rfl

theorem core : NormedSpace.Core ℂ (SchattenClass t ht H) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c A := by
    rw [norm_def, op_smul, schattenENorm_smul (by linarith), ENNReal.toReal_mul, norm_def, toReal_eNorm]
  norm_triangle A B := by
    rw [norm_def, norm_def, norm_def, op_add, ← ENNReal.toReal_add A.op_ne_top B.op_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨A.op_ne_top, B.op_ne_top⟩) (schattenENorm_add_le ht _ _)
  norm_eq_zero_iff A := by
    have ht0 : 0 < t := by linarith
    refine ⟨fun h => ?_, fun h => by rw [h, norm_def, op_zero, schattenENorm_zero ht0, ENNReal.toReal_zero]⟩
    have h1 : schattenENorm t A.op = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right A.op_ne_top
    have h2 := enorm_le_schattenENorm ht0 A.op
    rw [h1, nonpos_iff_eq_zero, eNorm_eq_zero] at h2
    exact op_injective h2

noncomputable instance : NormedAddCommGroup (SchattenClass t ht H) := NormedAddCommGroup.ofCore core
noncomputable instance : NormedSpace ℂ (SchattenClass t ht H) := NormedSpace.ofCore core

theorem norm_op_le (A : SchattenClass t ht H) : ‖A.op‖ ≤ ‖A‖ := by
  have h := enorm_le_schattenENorm (by linarith : 0 < t) A.op
  rw [norm_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono A.op_ne_top h

/-- **The Schatten classes are Banach spaces.** -/
instance [CompleteSpace H] : CompleteSpace (SchattenClass t ht H) := by
  have ht0 : 0 < t := by linarith
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have h1 : CauchySeq fun n => (u n).op := by
    rw [Metric.cauchySeq_iff'] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← op_sub]
    exact norm_op_le _
  obtain ⟨A, hA⟩ := cauchySeq_tendsto_of_complete h1
  have h2 : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, schattenENorm t (A - (u n).op) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun n hn => schattenENorm_le fun M e f he hf => ?_⟩
    have h3 : Tendsto (fun m => (∑ i, ‖diagEntries e f ((u m).op - (u n).op) i‖ₑ ^ t) ^ (1 / t)) atTop
        (𝓝 ((∑ i, ‖diagEntries e f (A - (u n).op) i‖ₑ ^ t) ^ (1 / t))) := by
      refine (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_finsetSum _ fun i _ => ?_)
      refine (ENNReal.continuous_rpow_const.tendsto _).comp ((continuous_eNorm.tendsto _).comp ?_)
      have h4 : Continuous fun T : H →L[ℂ] H => diagEntries e f T i := by
        unfold diagEntries
        exact continuous_const.inner (ContinuousLinearMap.apply ℂ H (e i)).continuous
      exact (h4.tendsto _).comp (hA.sub_const _)
    refine le_of_tendsto h3 (eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
    have h5 := hN m hm n hn
    rw [dist_eq_norm, norm_def, op_sub] at h5
    refine (le_schattenENorm t _ he hf).trans ?_
    have h6 : schattenENorm t ((u m).op - (u n).op) ≠ ⊤ := (u m - u n).op_ne_top
    exact (ENNReal.le_ofReal_iff_toReal_le h6 hε.le).2 h5.le
  obtain ⟨N₀, hN₀⟩ := h2 1 one_pos
  have h3 : schattenENorm t A ≠ ⊤ := by
    have e : A = (A - (u N₀).op) + (u N₀).op := by abel
    rw [e]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hN₀ N₀ le_rfl),
      (u N₀).op_ne_top⟩) (schattenENorm_add_le ht _ _)
  let A' : SchattenClass t ht H := ⟨A, h3⟩
  refine ⟨A', Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h2 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def, op_sub]
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN n hn)
  rw [ENNReal.toReal_ofReal (by positivity)] at h4
  exact h4.trans_lt (by linarith)

end SchattenClass

/-! ### Operators of finite rank -/

/-- The operator `x ↦ ∑ₖ sₖ ⟨vₖ, x⟩ uₖ`. -/
noncomputable def finiteRank {n : ℕ} (s : Fin n → ℝ) (u v : Fin n → H) : H →L[ℂ] H :=
  ∑ k, (s k : ℂ) • (innerSL ℂ (v k)).smulRight (u k)

theorem finiteRank_apply {n : ℕ} (s : Fin n → ℝ) (u v : Fin n → H) (x : H) :
    finiteRank s u v x = ∑ k, ((s k : ℂ) * ⟪v k, x⟫_ℂ) • u k := by
  simp only [finiteRank, ContinuousLinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  change (s k : ℂ) • (⟪v k, x⟫_ℂ • u k) = _
  rw [smul_smul]

/-- **The Schatten norm in terms of singular values.**  If `(uₖ)` and `(vₖ)` are orthonormal and `sₖ ≥ 0`, then
the Schatten norm of `∑ₖ sₖ ⟨vₖ, ·⟩ uₖ` is the `ℓ^t` norm of `(sₖ)`. -/
theorem schattenENorm_finiteRank {t : ℝ} (ht : 1 ≤ t) {n : ℕ} {s : Fin n → ℝ} (hs : ∀ k, 0 ≤ s k) {u v : Fin n → H}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    schattenENorm t (finiteRank s u v) = ENNReal.ofReal ((∑ k, s k ^ t) ^ (1 / t)) := by
  have ht0 : 0 < t := by linarith
  have hS : 0 ≤ ∑ k, s k ^ t := sum_nonneg fun k _ => Real.rpow_nonneg (hs k) _
  have hconv : ∀ {N : ℕ} (w : Fin N → ℂ), (∑ i, ‖w i‖ₑ ^ t) ^ (1 / t) = ENNReal.ofReal ((∑ i, ‖w i‖ ^ t) ^ (1 / t)) := by
    intro N w
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ht0.le]
  refine le_antisymm (schattenENorm_le fun N e f he hf => ?_) ?_
  · rw [hconv]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    let m : Fin N → Fin n → ℝ := fun i k => (‖⟪v k, e i⟫_ℂ‖ ^ 2 + ‖⟪u k, f i⟫_ℂ‖ ^ 2) / 2
    have hm0 : ∀ i k, 0 ≤ m i k := fun i k => by positivity
    have hrow : ∀ i, ∑ k, m i k ≤ 1 := fun i => by
      have h1 := hv.sum_inner_products_le (x := e i) (s := univ)
      have h2 := hu.sum_inner_products_le (x := f i) (s := univ)
      rw [he.1 i, one_pow] at h1
      rw [hf.1 i, one_pow] at h2
      simp only [m]
      rw [← sum_div, sum_add_distrib]
      linarith
    have hcol : ∀ k, ∑ i, m i k ≤ 1 := fun k => by
      have h1 := he.sum_inner_products_le (x := v k) (s := univ)
      have h2 := hf.sum_inner_products_le (x := u k) (s := univ)
      rw [hv.1 k, one_pow] at h1
      rw [hu.1 k, one_pow] at h2
      simp only [m]
      rw [← sum_div, sum_add_distrib]
      simp only [norm_inner_symm (v k), norm_inner_symm (u k)]
      linarith
    have hentry : ∀ i, ‖diagEntries e f (finiteRank s u v) i‖ ≤ ∑ k, m i k * s k := by
      intro i
      rw [diagEntries, finiteRank_apply, inner_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
      rw [inner_smul_right, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs k), norm_inner_symm (f i)]
      have h1 := two_mul_le_add_sq ‖⟪v k, e i⟫_ℂ‖ ‖⟪u k, f i⟫_ℂ‖
      simp only [m]
      nlinarith [hs k]
    have hjensen : ∀ i, (∑ k, m i k * s k) ^ t ≤ ∑ k, m i k * s k ^ t := by
      intro i
      set w := ∑ k, m i k with hw
      rcases (sum_nonneg fun k _ => hm0 i k : 0 ≤ ∑ k, m i k).eq_or_lt with h0 | h0
      · have h1 : ∀ k, m i k = 0 := fun k => (sum_eq_zero_iff_of_nonneg fun k _ => hm0 i k).1 h0.symm k (mem_univ k)
        simp [h1, Real.zero_rpow ht0.ne']
      · have h1 := Real.rpow_arith_mean_le_arith_mean_rpow univ (fun k => m i k / w) s
          (fun k _ => div_nonneg (hm0 i k) h0.le) (by rw [← sum_div, div_self h0.ne']) (fun k _ => hs k) ht
        have hw0 : w ≠ 0 := h0.ne'
        have h2 : ∑ k, m i k * s k = w * ∑ k, m i k / w * s k := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
          field_simp
        have h3 : ∑ k, m i k * s k ^ t = w * ∑ k, m i k / w * s k ^ t := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
          field_simp
        have h4 : 0 ≤ ∑ k, m i k / w * s k := sum_nonneg fun k _ => mul_nonneg (div_nonneg (hm0 i k) h0.le) (hs k)
        have h5 : w ^ t ≤ w := by
          calc w ^ t ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 (hrow i) ht
            _ = w := Real.rpow_one w
        rw [h2, h3, Real.mul_rpow h0.le h4]
        exact mul_le_mul h5 h1 (by positivity) h0.le
    calc ∑ i, ‖diagEntries e f (finiteRank s u v) i‖ ^ t ≤ ∑ i, ∑ k, m i k * s k ^ t :=
          sum_le_sum fun i _ => (Real.rpow_le_rpow (norm_nonneg _) (hentry i) ht0.le).trans (hjensen i)
      _ = ∑ k, (∑ i, m i k) * s k ^ t := by
          rw [sum_comm]; exact sum_congr rfl fun k _ => (sum_mul _ _ _).symm
      _ ≤ ∑ k, s k ^ t := sum_le_sum fun k _ => mul_le_of_le_one_left (Real.rpow_nonneg (hs k) _) (hcol k)
  · refine le_trans (le_of_eq ?_) (le_schattenENorm t (finiteRank s u v) hv hu)
    have h1 : ∀ i, diagEntries v u (finiteRank s u v) i = s i := by
      intro i
      rw [diagEntries, finiteRank_apply]
      simp only [orthonormal_iff_ite.1 hv, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
      rw [sum_ite_eq' univ i, if_pos (mem_univ i), inner_smul_right, orthonormal_iff_ite.1 hu, if_pos rfl, mul_one]
    rw [hconv]
    simp only [h1, Complex.norm_real, Real.norm_of_nonneg (hs _)]

/-! ### Failure of cotype -/

section failure
variable {t : ℝ} {ht : 1 ≤ t}

/-- The operator of rank one `x ↦ ⟨eⱼ, x⟩ eⱼ` as an element of the Schatten class. -/
noncomputable def diagUnit (t : ℝ) (ht : 1 ≤ t) {N : ℕ} {e : Fin N → H} (he : Orthonormal ℂ e) (j : Fin N) :
    SchattenClass t ht H :=
  ⟨(innerSL ℂ (e j)).smulRight (e j), by
    have h1 := schattenENorm_finiteRank ht (n := 1) (s := fun _ => 1) (fun _ => zero_le_one) (u := fun _ => e j)
      (v := fun _ => e j) ⟨fun _ => he.1 j, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
      ⟨fun _ => he.1 j, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
    have h2 : finiteRank (fun _ : Fin 1 => (1 : ℝ)) (fun _ => e j) (fun _ => e j) = (innerSL ℂ (e j)).smulRight (e j) := by
      simp [finiteRank]
    rw [h2] at h1
    change schattenENorm t _ ≠ ⊤
    rw [h1]; exact ENNReal.ofReal_ne_top⟩

theorem norm_diagUnit {N : ℕ} {e : Fin N → H} (he : Orthonormal ℂ e) (j : Fin N) : ‖diagUnit t ht he j‖ = 1 := by
  have h1 := schattenENorm_finiteRank ht (n := 1) (s := fun _ => 1) (fun _ => zero_le_one) (u := fun _ => e j)
    (v := fun _ => e j) ⟨fun _ => he.1 j, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
    ⟨fun _ => he.1 j, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have h2 : finiteRank (fun _ : Fin 1 => (1 : ℝ)) (fun _ => e j) (fun _ => e j) = (diagUnit t ht he j).op := by
    simp [finiteRank, diagUnit, SchattenClass.op]
  rw [SchattenClass.norm_def, ← h2, h1]
  simp

/-- The norm of a signed sum of the diagonal units is `N ^ (1 / t)`. -/
theorem norm_signed_diagUnit {N : ℕ} {e : Fin N → H} (he : Orthonormal ℂ e) (σ : Fin N → Bool) :
    ‖∑ j, sgn (σ j) • diagUnit t ht he j‖ = (N : ℝ) ^ (1 / t) := by
  have hu : Orthonormal ℂ fun j => ((sgn (σ j) : ℝ) : ℂ) • e j := by
    refine ⟨fun j => ?_, fun i j hij => ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_sgn, one_mul, he.1 j]
    · change ⟪((sgn (σ i) : ℝ) : ℂ) • e i, ((sgn (σ j) : ℝ) : ℂ) • e j⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, he.2 hij]; simp
  have h1 := schattenENorm_finiteRank ht (s := fun _ : Fin N => 1) (fun _ => zero_le_one) hu he
  have h2 : (∑ j, sgn (σ j) • diagUnit t ht he j).op =
      finiteRank (fun _ : Fin N => (1 : ℝ)) (fun j => ((sgn (σ j) : ℝ) : ℂ) • e j) e := by
    have h3 : ∀ s : Finset (Fin N), (∑ j ∈ s, sgn (σ j) • diagUnit t ht he j).op =
        ∑ j ∈ s, ((sgn (σ j) : ℝ) : ℂ) • (diagUnit t ht he j).op := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [SchattenClass.op_zero]
      | insert i s hi ih =>
          rw [sum_insert hi, sum_insert hi, SchattenClass.op_add, ih, ← Complex.coe_smul, SchattenClass.op_smul]
    rw [h3, finiteRank]
    refine sum_congr rfl fun j _ => ?_
    ext x
    simp [diagUnit, SchattenClass.op]
    exact smul_comm _ _ _
  rw [SchattenClass.norm_def, h2, h1]
  simp
  positivity

/-- **Growth of the cotype constants.**  If the cotype inequality holds in `S^t(H)` for the exponent `q` and for
`N` vectors with the constant `C`, and `dim H ≥ N`, then `C ≥ N ^ (1 / q - 1 / t)`. -/
theorem schatten_cotype_constant {q C : ℝ} {N : ℕ} (hN : 0 < N) {e : Fin N → H} (he : Orthonormal ℂ e)
    (h : ∀ x : Fin N → SchattenClass t ht H, (∑ j, ‖x j‖ ^ q) ^ (1 / q) ≤ C * radNorm 2 x) :
    (N : ℝ) ^ (1 / q - 1 / t) ≤ C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h (diagUnit t ht he)
  have e1 : radNorm 2 (diagUnit t ht he) = (N : ℝ) ^ (1 / t) := by
    simp only [radNorm, norm_signed_diagUnit, signAvg_const]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel two_ne_zero, Real.rpow_one]
  simp only [e1, norm_diagUnit, Real.one_rpow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  rw [Real.rpow_sub hN', div_le_iff₀ (by positivity)]
  exact h1

theorem exists_orthonormal_family (hH : ¬ FiniteDimensional ℂ H) (N : ℕ) : ∃ e : Fin N → H, Orthonormal ℂ e := by
  let b := Module.Basis.ofVectorSpace ℂ H
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex ℂ H) := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hH (Module.Finite.of_basis b)
  let φ := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℂ H)
  have h1 : LinearIndependent ℂ fun n : ℕ => b (φ n) := b.linearIndependent.comp _ φ.injective
  have h2 := InnerProductSpace.gramSchmidtNormed_orthonormal h1
  exact ⟨_, h2.comp (fun j : Fin N => (j : ℕ)) Fin.val_injective⟩

/-- **The Schatten class of an infinite-dimensional Hilbert space has no cotype `q < t`.** -/
theorem schatten_not_cotype (hH : ¬ FiniteDimensional ℂ H) {q : ℝ} (hq : 0 < q) (hqt : q < t) :
    ¬ HasCotype (SchattenClass t ht H) q := by
  rintro ⟨C, hC⟩
  have hδ : 0 < 1 / q - 1 / t := sub_pos.2 (one_div_lt_one_div_of_lt hq hqt)
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / q - 1 / t)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, h3, h4⟩ := ((h2.eventually_gt_atTop C).and (eventually_gt_atTop 0)).exists
  obtain ⟨e, he⟩ := exists_orthonormal_family hH N
  exact absurd (schatten_cotype_constant h4 he (hC N)) (not_le.2 h3)

/-- **Failure of the inequality of Rubio de Francia type in Schatten classes.**  If `H` is an
infinite-dimensional Hilbert space, `1 ≤ t < ∞` and `0 < q < t`, then `S^t(H)` does not satisfy the inequality
with an `ℓ^q` sum on `L^p`, for any `1 < p < ∞`. -/
theorem schatten_not_rubio [CompleteSpace H] (hH : ¬ FiniteDimensional ℂ H) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hqt : q < t) : ¬ HasRubio (SchattenClass t ht H) p q := fun h =>
  schatten_not_cotype hH hq hqt (h.hasCotype hp hq)

end failure

end IntervalDecompositionExtrapolation
