import IntervalDecompositionExtrapolation.Extrapolation
import IntervalDecompositionExtrapolation.LineTransference

/-!
# Endpoint extrapolation of upper decompositions

Upper decompositions of a Banach space `X` are dual to lower decompositions of the dual space.  No
reflexivity is needed, because only bounded functions are tested against each other.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Norming pairings -/

section pairing
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- A bilinear pairing of `E` and `G` such that the unit ball of `G` norms `E`. -/
structure Norming (B : E →L[ℂ] G →L[ℂ] ℂ) : Prop where
  bound : ∀ e g, ‖B e g‖ ≤ ‖e‖ * ‖g‖
  attain : ∀ e, ∀ ε : ℝ, 0 < ε → ∃ g, ‖g‖ ≤ 1 ∧ (1 - ε) * ‖e‖ ≤ (B e g).re

theorem norming_dual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Norming (ContinuousLinearMap.apply ℂ ℂ : X →L[ℂ] (StrongDual ℂ X) →L[ℂ] ℂ) where
  bound x φ := by
    rw [ContinuousLinearMap.apply_apply, mul_comm]; exact φ.le_opNorm x
  attain x ε hε := by
    obtain ⟨φ, h1, h2⟩ := exists_dual_vector'' ℂ x
    refine ⟨φ, h1, ?_⟩
    rw [ContinuousLinearMap.apply_apply, h2]
    simp only [Complex.coe_algebraMap, Complex.ofReal_re]
    nlinarith [norm_nonneg x]

theorem norming_predual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Norming (ContinuousLinearMap.id ℂ (StrongDual ℂ X)) where
  bound φ x := φ.le_opNorm x
  attain φ ε hε := by
    rcases eq_or_ne φ 0 with rfl | hφ
    · exact ⟨0, by simp, by simp⟩
    have h0 : 0 < ‖φ‖ := norm_pos_iff.2 hφ
    obtain ⟨x, hx, hxr⟩ := φ.exists_lt_apply_of_lt_opNorm (r := (1 - ε) * ‖φ‖) (by nlinarith)
    rcases eq_or_ne (φ x) 0 with h1 | h1
    · rw [h1, norm_zero] at hxr
      exact ⟨0, by simp, by simpa using hxr.le⟩
    · have h2 : ‖φ x‖ ≠ 0 := norm_ne_zero_iff.2 h1
      refine ⟨((starRingEnd ℂ) (φ x) / ‖φ x‖) • x, ?_, ?_⟩
      · rw [norm_smul, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self h2, one_mul]
        exact hx.le
      · have h3 : φ (((starRingEnd ℂ) (φ x) / ‖φ x‖) • x) = (‖φ x‖ : ℂ) := by
          rw [map_smul, smul_eq_mul, div_mul_eq_mul_div, mul_comm, Complex.mul_conj', sq, mul_div_assoc,
            div_self (by exact_mod_cast h2), mul_one]
        change _ ≤ (φ _).re
        rw [h3, Complex.ofReal_re]
        exact hxr.le

variable {B : E →L[ℂ] G →L[ℂ] ℂ}

theorem integrable_pairing {F : ℝ → E} {g : ℝ → G} (hF : Bd F) (hg : Bd g) :
    Integrable (fun t => B (F t) (g t)) circ := by
  obtain ⟨M, hM⟩ := hF.bound
  obtain ⟨K, hK⟩ := hg.bound
  have h1 : AEStronglyMeasurable (fun t => B (F t) (g t)) circ :=
    (B.continuous₂.comp_stronglyMeasurable (hF.meas.prodMk hg.meas)).aestronglyMeasurable
  refine Integrable.of_bound h1 (‖B‖ * M * K) (Filter.Eventually.of_forall fun t => ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (B.le_opNorm₂ _ _).trans ?_
  gcongr
  · exact hM t
  · exact hK t

/-- Hölder's inequality for a pairing. -/
theorem Norming.holder (hB : Norming B) {p p' : ℝ} (hpp : p.HolderConjugate p') {F : ℝ → E} {g : ℝ → G} (hF : Bd F)
    (hg : Bd g) : ‖∫ t, B (F t) (g t) ∂circ‖ₑ ≤ circleNorm p F * circleNorm p' g := by
  have hF' := circleNorm_rpow hpp.pos hF.meas
  have hg' := circleNorm_rpow hpp.symm.pos hg.meas
  calc ‖∫ t, B (F t) (g t) ∂circ‖ₑ ≤ ∫⁻ t, ‖B (F t) (g t)‖ₑ ∂circ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, (fun t => ‖F t‖ₑ) t * (fun t => ‖g t‖ₑ) t ∂circ := lintegral_mono fun t => by
        simp only
        rw [← ofReal_norm, ← ofReal_norm (F t), ← ofReal_norm (g t), ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hB.bound _ _)
    _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq circ hpp hF.meas.eNorm.aemeasurable hg.meas.eNorm.aemeasurable
    _ = _ := by
        rw [← hF', ← hg', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hpp.pos.ne',
          mul_one_div_cancel hpp.symm.pos.ne', ENNReal.rpow_one, ENNReal.rpow_one]

/-- Almost norming functions for trigonometric polynomials. -/
theorem Norming.exists_norming (hB : Norming B) {p p' : ℝ} (hpp : p.HolderConjugate p') (S : Finset ℤ) (c : ℤ → E)
    {η : ℝ} (hη : 0 < η) : ∃ g : ℝ → G, Bd g ∧ circleNorm p' g ≤ 1 ∧
      (circleNorm p (trigPoly S c)).toReal - η ≤ (∫ t, B (trigPoly S c t) (g t) ∂circ).re := by
  have hp0 := hpp.pos
  have hp'0 := hpp.symm.pos
  have hp1 : 0 < p - 1 := by linarith [hpp.lt]
  set F := trigPoly S c with hF
  have hFB : Bd F := bd_trigPoly S c
  obtain ⟨N, f, hf, hfF⟩ := exists_step_near S c (by positivity : 0 < η / 4)
  set a := (circleNorm p f).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hft : circleNorm p f ≠ ⊤ := hf.toBd.circleNorm_ne_top hp0
  have hD : Bd fun t => F t - f t := hFB.sub hf.toBd
  have hFa : (circleNorm p F).toReal ≤ a + η / 4 := by
    have h1 : F = fun t => f t + (F t - f t) := by funext t; abel
    have h2 : circleNorm p (fun t => F t - f t) ≤ ENNReal.ofReal (η / 4) :=
      circleNorm_le_bound hp0 hD.meas fun t => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfF t)
    have h3 : circleNorm p F ≤ circleNorm p f + ENNReal.ofReal (η / 4) := by
      rw [h1]; exact (circleNorm_add_le hpp.lt.le hf.meas hD.meas).trans (add_le_add le_rfl h2)
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hft, ENNReal.ofReal_ne_top⟩) h3
    rwa [ENNReal.toReal_add hft ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h4
  rcases ha0.eq_or_lt with h0 | h0
  · refine ⟨fun _ => 0, bd_const 0, by rw [show (fun _ : ℝ => (0 : G)) = 0 from rfl, circleNorm_zero]; exact zero_le, ?_⟩
    simp only [map_zero, integral_zero, Complex.zero_re]
    linarith
  -- the norming function of the step function
  set ε := η / (4 * a) with hε
  have hε0 : 0 < ε := by positivity
  choose ω hω1 hω2 using fun e : E => hB.attain e ε hε0
  let v : ℤ → E := fun j => f (j / 2 ^ N)
  have hv : ∀ t, f t = v (idx N t) := fun t => hf.const _ _ (by
    rw [idx, idx]
    have h0 : (0 : ℝ) < 2 ^ N := by positivity
    rw [mul_div_cancel₀ _ h0.ne', Int.ceil_intCast])
  let g : ℝ → G := fun t => ((a ^ (-(p - 1)) * ‖f t‖ ^ (p - 1) : ℝ) : ℂ) • ω (v (idx N t))
  obtain ⟨M, hM⟩ := hf.bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgn : ∀ t, ‖g t‖ ≤ a ^ (-(p - 1)) * ‖f t‖ ^ (p - 1) := fun t => by
    simp only [g]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hω1 _)
  have hgB : Bd g := by
    refine ⟨?_, a ^ (-(p - 1)) * M ^ (p - 1), fun t => (hgn t).trans (by gcongr; exact hM t)⟩
    have e : g = (fun j : ℤ => ((a ^ (-(p - 1)) * ‖v j‖ ^ (p - 1) : ℝ) : ℂ) • ω (v j)) ∘ idx N := by
      funext t; simp only [g, Function.comp, hv t]
    rw [e]
    exact StronglyMeasurable.of_discrete.comp_measurable (measurable_idx N)
  have hfp : ∫ t, ‖f t‖ ^ p ∂circ = a ^ p := by
    have h1 := circleNorm_eq_ofReal hp0 hf.toBd
    have h2 : 0 ≤ circlePow p f := circlePow_nonneg _ _
    rw [ha, h1, ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul h2, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rfl
  have hfi : Integrable (fun t => ‖f t‖ ^ p) circ := by
    refine Integrable.of_bound (hf.meas.norm.measurable.pow_const p).aestronglyMeasurable (M ^ p)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr; exact hM t
  have hg1 : circleNorm p' g ≤ 1 := by
    rw [circleNorm_eq_ofReal hp'0 hgB, ENNReal.ofReal_le_one]
    refine Real.rpow_le_one (circlePow_nonneg _ _) ?_ (by positivity)
    have e1 : (p - 1) * p' = p := hpp.sub_one_mul_conj
    calc circlePow p' g ≤ ∫ t, a ^ (-p) * ‖f t‖ ^ p ∂circ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity) (hfi.const_mul _)
            (Filter.Eventually.of_forall fun t => ?_)
          simp only
          refine (Real.rpow_le_rpow (norm_nonneg _) (hgn t) hp'0.le).trans (le_of_eq ?_)
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha0, ← Real.rpow_mul (norm_nonneg _),
            neg_mul, e1]
      _ = 1 := by
          rw [integral_const_mul, hfp, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero]
  refine ⟨g, hgB, hg1, ?_⟩
  have i1 : Integrable (fun t => B (f t) (g t)) circ := integrable_pairing hf.toBd hgB
  have i2 : Integrable (fun t => B (F t - f t) (g t)) circ := integrable_pairing hD hgB
  have h1 : (1 - ε) * a ≤ (∫ t, B (f t) (g t) ∂circ).re := by
    have e2 : (∫ t, B (f t) (g t) ∂circ).re = ∫ t, (B (f t) (g t)).re ∂circ :=
      (integral_re i1).symm
    have e3 : (1 - ε) * a = ∫ t, (1 - ε) * a ^ (-(p - 1)) * ‖f t‖ ^ p ∂circ := by
      rw [integral_const_mul, hfp, mul_assoc, ← Real.rpow_add h0]
      congr 1
      rw [show -(p - 1) + p = 1 by ring, Real.rpow_one]
    rw [e2, e3]
    refine integral_mono (hfi.const_mul _) i1.re fun t => ?_
    simp only [g]
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have h2 := hω2 (v (idx N t))
    rw [← hv t] at h2 ⊢
    have h3 : ‖f t‖ ^ p = ‖f t‖ ^ (p - 1) * ‖f t‖ := by
      rcases (norm_nonneg (f t)).eq_or_lt with h4 | h4
      · rw [← h4, Real.zero_rpow hp0.ne', mul_zero]
      · nth_rewrite 3 [← Real.rpow_one ‖f t‖]
        rw [← Real.rpow_add h4, sub_add_cancel]
    rw [h3]
    calc _ = a ^ (-(p - 1)) * ‖f t‖ ^ (p - 1) * ((1 - ε) * ‖f t‖) := by ring
      _ ≤ _ := by gcongr
  have h2 : ‖∫ t, B (F t - f t) (g t) ∂circ‖ ≤ η / 4 := by
    have h3 := hB.holder hpp hD hgB
    have h4 : circleNorm p (fun t => F t - f t) ≤ ENNReal.ofReal (η / 4) :=
      circleNorm_le_bound hp0 hD.meas fun t => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hfF t)
    have h5 : ‖∫ t, B (F t - f t) (g t) ∂circ‖ₑ ≤ ENNReal.ofReal (η / 4) :=
      h3.trans ((mul_le_mul' h4 hg1).trans (mul_one _).le)
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    exact h5
  have h3 : ∫ t, B (F t) (g t) ∂circ = ∫ t, B (f t) (g t) ∂circ + ∫ t, B (F t - f t) (g t) ∂circ := by
    rw [← integral_add i1 i2]
    congr 1; funext t
    rw [map_sub, ContinuousLinearMap.sub_apply]; ring
  rw [h3, Complex.add_re]
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
  have h5 : (1 - ε) * a = a - η / 4 := by rw [hε]; field_simp
  linarith

variable [CompleteSpace E] [CompleteSpace G]

/-- The pairing of a trigonometric polynomial with a bounded function in terms of coefficients. -/
theorem integral_pairing (S : Finset ℤ) (c : ℤ → E) {g : ℝ → G} (hg : Bd g) :
    ∫ t, B (trigPoly S c t) (g t) ∂circ = ∑ n ∈ S, B (c n) (coef g (-n)) := by
  have h1 : ∀ t, B (trigPoly S c t) (g t) = ∑ n ∈ S, B (c n) (expi (-(((-n : ℤ) : ℝ) * t)) • g t) := fun t => by
    rw [trigPoly, map_sum, ContinuousLinearMap.sum_apply]
    refine sum_congr rfl fun n _ => ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, map_smul]
    congr 2; push_cast; ring
  simp only [h1]
  rw [integral_finsetSum _ fun n _ => (B (c n)).integrable_comp (integrable_coef hg (-n))]
  refine sum_congr rfl fun n _ => ?_
  rw [(B (c n)).integral_comp_comm (integrable_coef hg (-n))]
  rfl

end pairing

/-! ### From lower to upper estimates -/

theorem mem_reflect {a b n : ℤ} : -n ∈ Ico (1 - b) (1 - a) ↔ n ∈ Ico a b := by
  simp only [mem_Ico]; omega

theorem disjoint_reflect {a b a' b' : ℤ} (h : Disjoint (Ico a b) (Ico a' b')) :
    Disjoint (Ico (1 - b) (1 - a)) (Ico (1 - b') (1 - a')) := by
  refine Finset.disjoint_left.2 fun n h1 h2 => ?_
  rw [← neg_neg n, mem_reflect] at h1 h2
  exact Finset.disjoint_left.1 h h1 h2

section duality
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Lower estimates of the dual space imply upper estimates. -/
theorem LowerFin.upper_of_dual {p p' q q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q') {L : ℝ≥0}
    (h : LowerFin (StrongDual ℂ X) (ENNReal.ofReal q') p' L) : UpperFin X (ENNReal.ofReal q) p (3 * L) := by
  intro N a b hd S c hS
  set B := (ContinuousLinearMap.apply ℂ ℂ : X →L[ℂ] (StrongDual ℂ X) →L[ℂ] ℂ) with hB
  have hN : Norming B := norming_dual X
  set F := trigPoly S c with hF
  have hFt : circleNorm p F ≠ ⊤ := (bd_trigPoly S c).circleNorm_ne_top hpp.pos
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨g, hg, hg1, hgF⟩ := hN.exists_norming hpp S c (show (0 : ℝ) < η from hη)
  have h1 : circleNorm p F ≤ ‖∫ t, B (F t) (g t) ∂circ‖ₑ + η := by
    have h2 := Complex.re_le_norm (∫ t, B (F t) (g t) ∂circ)
    calc circleNorm p F = ENNReal.ofReal (circleNorm p F).toReal := (ENNReal.ofReal_toReal hFt).symm
      _ ≤ ENNReal.ofReal (‖∫ t, B (F t) (g t) ∂circ‖ + η) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (NNReal.coe_nonneg η), ENNReal.ofReal_coe_nnreal, ofReal_norm]
  refine h1.trans (add_le_add ?_ le_rfl)
  have h2 : ∫ t, B (F t) (g t) ∂circ = ∑ i, ∫ t, B (trigPoly (S ∩ Ico (a i) (b i)) c t)
      (part (Ico (1 - b i) (1 - a i)) g t) ∂circ := by
    rw [integral_pairing S c hg]
    have e1 : S = univ.biUnion fun i => S ∩ Ico (a i) (b i) := by
      ext n
      simp only [mem_biUnion, mem_univ, true_and, mem_inter]
      exact ⟨fun hn => (hS n hn).imp fun i hi => ⟨hn, hi⟩, fun ⟨i, hn, _⟩ => hn⟩
    conv_lhs => rw [e1]
    rw [sum_biUnion fun i _ j _ hij => (hd i j hij).mono inter_subset_right inter_subset_right]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_pairing _ c (bd_part _ _)]
    refine sum_congr rfl fun n hn => ?_
    rw [part, coef_trigPoly, if_pos (mem_reflect.2 (mem_inter.1 hn).2)]
  rw [h2]
  have hL := h.bounded hpp.symm.lt (a := fun i => 1 - b i) (b := fun i => 1 - a i)
    (fun i j hij => disjoint_reflect (hd i j hij)) hg
  rw [seqNorm_ofReal hqq.symm.pos, tsum_fintype] at hL
  rw [seqNorm_ofReal hqq.pos, tsum_fintype]
  calc _ ≤ ∑ i, circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c) * circleNorm p' (part (Ico (1 - b i) (1 - a i)) g) :=
        (eNorm_sum_le _ _).trans (sum_le_sum fun i _ => hN.holder hpp (bd_trigPoly _ _) (bd_part _ _))
    _ ≤ (∑ i, circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c) ^ q) ^ (1 / q) *
          (∑ i, circleNorm p' (part (Ico (1 - b i) (1 - a i)) g) ^ q') ^ (1 / q') :=
        ENNReal.inner_le_Lp_mul_Lq univ _ _ hqq
    _ ≤ (∑ i, circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c) ^ q) ^ (1 / q) * (3 * L * 1) := by
        gcongr
        exact hL.trans (by gcongr)
    _ = _ := by push_cast; ring

/-- Upper estimates, together with the boundedness of the Riesz projection, imply lower estimates of the dual
space. -/
theorem UpperFin.lower_dual {p p' q q' : ℝ} (hpp : p.HolderConjugate p') (hqq : q.HolderConjugate q') {U : ℝ≥0}
    (h : UpperFin X (ENNReal.ofReal q) p U) (hR : RieszBounded X p) :
    ∃ L : ℝ≥0, LowerFin (StrongDual ℂ X) (ENNReal.ofReal q') p' L := by
  obtain ⟨C, hC⟩ := hR.lowerFin hpp.lt.le
  have hsb := hC.singleBound ENNReal.top_ne_zero hpp.lt
  have hq0 := hqq.pos
  have hq'0 := hqq.symm.pos
  refine ⟨U * (3 * C), fun N a b hd S c => ?_⟩
  set B := ContinuousLinearMap.id ℂ (StrongDual ℂ X) with hB
  have hN : Norming B := norming_predual X
  set g := trigPoly S c with hg
  have hgt : circleNorm p' g ≠ ⊤ := (bd_trigPoly S c).circleNorm_ne_top hpp.symm.pos
  have hut : ∀ i, circleNorm p' (trigPoly (S ∩ Ico (a i) (b i)) c) ≠ ⊤ := fun i =>
    (bd_trigPoly _ c).circleNorm_ne_top hpp.symm.pos
  set u : Fin N → ℝ := fun i => (circleNorm p' (trigPoly (S ∩ Ico (a i) (b i)) c)).toReal with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => ENNReal.toReal_nonneg
  set K : ℝ := (circleNorm p' g).toReal * (U * (3 * C)) with hK
  have hK0 : 0 ≤ K := by have : 0 ≤ (circleNorm p' g).toReal := ENNReal.toReal_nonneg; positivity
  -- the dual estimate
  have key : ∀ l : Fin N → ℝ, (∀ i, 0 ≤ l i) → ∑ i, l i * u i ≤ K * (∑ i, l i ^ q) ^ (1 / q) := by
    intro l hl
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set Λ := ∑ i, l i with hΛ
    have hΛ0 : 0 ≤ Λ := sum_nonneg fun i _ => hl i
    set η := ε / (Λ + 1) with hη
    have hη0 : 0 < η := by positivity
    choose f hf hf1 hfu using fun i => hN.exists_norming hpp.symm (S ∩ Ico (a i) (b i)) c hη0
    let I : Fin N → Finset ℤ := fun i => Ico (1 - b i) (1 - a i)
    have hId : ∀ i j, i ≠ j → Disjoint (I i) (I j) := fun i j hij => disjoint_reflect (hd i j hij)
    let d : ℤ → X := fun m => ∑ i, if m ∈ I i then (l i : ℂ) • coef (f i) m else 0
    have hdi : ∀ i, ∀ m ∈ I i, d m = (l i : ℂ) • coef (f i) m := fun i m hm => by
      simp only [d]
      rw [sum_eq_single i, if_pos hm]
      · intro j _ hji
        exact if_neg fun hj => Finset.disjoint_left.1 (hId j i hji) hj hm
      · exact fun h => absurd (mem_univ i) h
    let T : Finset ℤ := univ.biUnion I
    have hTI : ∀ i, T ∩ I i = I i := fun i => inter_eq_right.2 (subset_biUnion_of_mem I (mem_univ i))
    have h1 : circleNorm p (trigPoly T d) ≤ U * ENNReal.ofReal (3 * C * (∑ i, l i ^ q) ^ (1 / q)) := by
      refine (h N (fun i => 1 - b i) (fun i => 1 - a i) hId T d fun n hn => by simpa [T, I] using hn).trans ?_
      gcongr
      have h2 : ∀ i, circleNorm p (trigPoly (T ∩ Ico (1 - b i) (1 - a i)) d) ≤ 3 * C * ENNReal.ofReal (l i) := by
        intro i
        have e1 : trigPoly (T ∩ Ico (1 - b i) (1 - a i)) d = fun t => (l i : ℂ) • part (I i) (f i) t := by
          funext t
          have : T ∩ Ico (1 - b i) (1 - a i) = I i := hTI i
          rw [this, part, trigPoly, trigPoly, smul_sum]
          refine sum_congr rfl fun m hm => ?_
          rw [hdi i m hm, smul_comm]
        rw [e1]
        refine (circleNorm_const_smul _ _ (bd_part _ _).meas).trans ?_
        rw [← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (hl i), mul_comm]
        gcongr
        calc circleNorm p (part (I i) (f i)) ≤ 3 * C * circleNorm p (f i) := hsb _ _ _ (hf i)
          _ ≤ 3 * C * 1 := by gcongr; exact hf1 i
          _ = _ := mul_one _
      refine (seqNorm_mono h2).trans (le_of_eq ?_)
      rw [seqNorm_const_mul (by simpa using hq0), seqNorm_ofReal hq0, tsum_fintype,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_ofNat, ← ENNReal.ofReal_rpow_of_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg (hl i) _)
          (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hl i) _]
      congr 2
      exact sum_congr rfl fun i _ => ENNReal.ofReal_rpow_of_nonneg (hl i) hq0.le
    have h2 : ∫ t, B (g t) (trigPoly T d t) ∂circ =
        ∑ i, (l i : ℂ) * ∫ t, B (trigPoly (S ∩ Ico (a i) (b i)) c t) (f i t) ∂circ := by
      rw [integral_pairing S c (bd_trigPoly T d)]
      have e2 : ∀ i, (l i : ℂ) * ∫ t, B (trigPoly (S ∩ Ico (a i) (b i)) c t) (f i t) ∂circ =
          ∑ n ∈ S, if n ∈ Ico (a i) (b i) then (l i : ℂ) * B (c n) (coef (f i) (-n)) else 0 := fun i => by
        rw [integral_pairing _ c (hf i), mul_sum, ← filter_mem_eq_inter, sum_filter]
      simp only [e2]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [coef_trigPoly]
      have e3 : (if -n ∈ T then d (-n) else 0) = d (-n) := by
        split_ifs with hnT
        · rfl
        · symm
          simp only [d]
          refine sum_eq_zero fun i _ => if_neg fun hi => hnT ?_
          exact mem_biUnion.2 ⟨i, mem_univ i, hi⟩
      rw [e3]
      simp only [d, map_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : n ∈ Ico (a i) (b i)
      · rw [if_pos hi, if_pos (mem_reflect.2 hi), map_smul, smul_eq_mul]
      · rw [if_neg hi, if_neg fun h => hi (mem_reflect.1 h), map_zero]
    have h3 : ‖∫ t, B (g t) (trigPoly T d t) ∂circ‖ ≤ K * (∑ i, l i ^ q) ^ (1 / q) := by
      have h4 := (hN.holder hpp.symm (bd_trigPoly S c) (bd_trigPoly T d)).trans (mul_le_mul_right h1 _)
      rw [← ofReal_norm, ← hg, ← ENNReal.ofReal_toReal hgt, ← ENNReal.ofReal_coe_nnreal (p := U),
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg U), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_le_ofReal_iff] at h4
      · refine h4.trans (le_of_eq ?_); rw [hK]; ring
      · have h5 : 0 ≤ (circleNorm p' g).toReal := ENNReal.toReal_nonneg
        have h6 : 0 ≤ ∑ i, l i ^ q := sum_nonneg fun i _ => Real.rpow_nonneg (hl i) _
        positivity
    have h4 : ∑ i, l i * (u i - η) ≤ ‖∫ t, B (g t) (trigPoly T d t) ∂circ‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [h2, Complex.re_sum]
      refine sum_le_sum fun i _ => ?_
      rw [Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left (hfu i) (hl i)
    have h5 : ∑ i, l i * (u i - η) = ∑ i, l i * u i - Λ * η := by
      simp only [mul_sub]; rw [sum_sub_distrib, hΛ, sum_mul]
    have h6 : Λ * η ≤ ε := by
      rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- the choice of the weights
  set V := ∑ i, u i ^ q' with hV
  have hV0 : 0 ≤ V := sum_nonneg fun i _ => Real.rpow_nonneg (hu0 i) _
  have hfinal : V ^ (1 / q') ≤ K := by
    rcases hV0.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by positivity)]; exact hK0
    have h1 := key (fun i => u i ^ (q' - 1)) fun i => Real.rpow_nonneg (hu0 i) _
    have hq'1 : 0 < q' - 1 := by linarith [hqq.symm.lt]
    have e1 : ∀ i, u i ^ (q' - 1) * u i = u i ^ q' := fun i => by
      rcases (hu0 i).eq_or_lt with h2 | h2
      · rw [← h2, Real.zero_rpow hq'0.ne', mul_zero]
      · nth_rewrite 2 [← Real.rpow_one (u i)]
        rw [← Real.rpow_add h2, sub_add_cancel]
    have e2 : ∀ i, (u i ^ (q' - 1)) ^ q = u i ^ q' := fun i => by
      rw [← Real.rpow_mul (hu0 i), hqq.symm.sub_one_mul_conj]
    simp only [e1, e2] at h1
    rw [← hV] at h1
    have h2 : V = V ^ (1 / q') * V ^ (1 / q) := by
      rw [← Real.rpow_add h0, show 1 / q' + 1 / q = 1 by simpa [one_div] using hqq.symm.inv_add_inv_eq_one,
        Real.rpow_one]
    have h3 : 0 < V ^ (1 / q) := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    rw [← h2]; exact h1
  rw [seqNorm_ofReal hq'0, tsum_fintype]
  have e3 : ∀ i, circleNorm p' (trigPoly (S ∩ Ico (a i) (b i)) c) ^ q' = ENNReal.ofReal (u i ^ q') := fun i => by
    rw [← ENNReal.ofReal_rpow_of_nonneg (hu0 i) hq'0.le, hu, ENNReal.ofReal_toReal (hut i)]
  simp only [e3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => Real.rpow_nonneg (hu0 i) _,
    ENNReal.ofReal_rpow_of_nonneg hV0 (by positivity)]
  refine (ENNReal.ofReal_le_ofReal hfinal).trans (le_of_eq ?_)
  rw [hK, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hgt, mul_comm]
  congr 1
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg U), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_ofNat]
  push_cast; rfl

/-! ### The extrapolation theorem -/

theorem theta_conj {p p' r r' : ℝ} (hp : p.HolderConjugate p') (hr : r.HolderConjugate r') :
    theta p' r' = theta p r := by
  have e1 : p / (p - 1) = p' := hp.conjugate_eq.symm
  have e2 : r / (r - 1) = r' := hr.conjugate_eq.symm
  have e3 : p' / (p' - 1) = p := hp.symm.conjugate_eq.symm
  have e4 : r' / (r' - 1) = r := hr.symm.conjugate_eq.symm
  rw [theta, theta, e1, e2, e3, e4, min_comm]

/-- **Endpoint extrapolation of upper decompositions.**  Let `1 < p, q, r, s < ∞`, let
`θ = min (p / r) (p' / r')`, and let `1 - 1 / s = θ (1 - 1 / q)`, that is, `s' = q' / θ`.  Let `X` be a Banach
space such that the Riesz projection is bounded on `L^p(𝕋; X)`.  If `X` has upper `ℓ^q (L^p)` decompositions,
then it has upper `ℓ^s (L^r)` decompositions. -/
theorem HasUpper.extrapolate {p q r s : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (hsq : 1 - 1 / s = theta p r * (1 - 1 / q)) (hR : RieszBounded X p)
    (h : HasUpper X (ENNReal.ofReal q) p) : HasUpper X (ENNReal.ofReal s) r := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simpa using (by linarith : 0 < q)
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using (by linarith : 0 < s)
  have hpp := Real.HolderConjugate.conjExponent hp
  have hqq := Real.HolderConjugate.conjExponent hq
  have hrr := Real.HolderConjugate.conjExponent hr
  have hss := Real.HolderConjugate.conjExponent hs
  set p' := Real.conjExponent p
  set q' := Real.conjExponent q
  set r' := Real.conjExponent r
  set s' := Real.conjExponent s
  obtain ⟨U, hU⟩ := h
  obtain ⟨L, hL⟩ := ((upperPartition_iff_upperFin hq0).1 hU).lower_dual hpp hqq hR
  have hq'0 : ENNReal.ofReal q' ≠ 0 := by simpa using hqq.symm.pos
  have h1 : HasLower (StrongDual ℂ X) (ENNReal.ofReal q') p' := ⟨L, (lowerPartition_iff_lowerFin hq'0).2 hL⟩
  have h2 := h1.extrapolate (ENNReal.one_le_ofReal.2 hqq.symm.lt.le) hpp.symm.lt hrr.symm.lt
  rw [theta_conj hpp hrr] at h2
  have hθ := theta_pos hp hr
  have e1 : q' / theta p r = s' := by
    have e2 : 1 - 1 / s = 1 / s' := by have := hss.inv_add_inv_eq_one; simp only [one_div]; linarith
    have e3 : 1 - 1 / q = 1 / q' := by have := hqq.inv_add_inv_eq_one; simp only [one_div]; linarith
    rw [e2, e3] at hsq
    have h3 := hqq.symm.pos
    have h4 := hss.symm.pos
    field_simp at hsq ⊢
    linarith
  rw [← ENNReal.ofReal_div_of_pos hθ, e1] at h2
  obtain ⟨L', hL'⟩ := h2
  have hs'0 : ENNReal.ofReal s' ≠ 0 := by simpa using hss.symm.pos
  exact ⟨3 * L', (upperPartition_iff_upperFin hs0).2
    (((lowerPartition_iff_lowerFin hs'0).1 hL').upper_of_dual hrr hss)⟩

end duality

end IntervalDecompositionExtrapolation
