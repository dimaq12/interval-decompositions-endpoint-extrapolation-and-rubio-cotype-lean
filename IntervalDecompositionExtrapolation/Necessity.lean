import IntervalDecompositionExtrapolation.Decompositions

/-!
# A necessary condition for lower decompositions

If a nonzero space has lower `ℓ^q (L^p)` decompositions, then `q ≥ p`.  The test functions are sums of
modulated translates of a Fejér kernel, whose moduli form a partition of unity.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-- The translates of the Fejér kernel of order `N` by the multiples of `1 / N` have sum `N`. -/
theorem sum_norm_fejer_translates {N : ℕ} (hN : 0 < N) (t : ℝ) :
    ∑ j ∈ range N, ‖fejer N (t - j / N)‖ = N := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN'
  have h1 : ∀ s, ‖fejer N s‖ = (N : ℝ)⁻¹ * ‖∑ k ∈ range N, expi (k * s)‖ ^ 2 := fun s => by
    rw [fejer_eq N hN, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [h1]
  rw [← mul_sum]
  have h2 : ∑ j ∈ range N, ‖∑ k ∈ range N, expi (k * (t - j / N))‖ ^ 2 = (N : ℝ) * N := by
    have h3 : ∀ j : ℕ, ((‖∑ k ∈ range N, expi (k * (t - j / N))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ range N, ∑ m ∈ range N, expi (((k : ℤ) - m : ℤ) * t) * expi (-(((k : ℤ) - m : ℤ) / N)) ^ j := by
      intro j
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
      rw [conj_expi, ← expi_add, ← expi_natCast_mul, ← expi_add]
      congr 1; push_cast; ring
    have h4 : ∀ k ∈ range N, ∀ m ∈ range N,
        ∑ j ∈ range N, expi (((k : ℤ) - m : ℤ) * t) * expi (-(((k : ℤ) - m : ℤ) / N)) ^ j =
          if m = k then (N : ℂ) else 0 := by
      intro k hk m hm
      rw [← mul_sum]
      split_ifs with h
      · subst h; simp [expi_zero]
      · set w := expi (-(((k : ℤ) - m : ℤ) / N)) with hw
        have hw1 : w ^ N = 1 := by
          rw [hw, ← expi_natCast_mul]
          have : (N : ℝ) * -(((k : ℤ) - m : ℤ) / N) = ((m - k : ℤ) : ℝ) := by push_cast; field_simp; ring
          rw [this, expi_intCast]
        have hw2 : w ≠ 1 := by
          intro h1
          have h5 := le_norm_one_sub_expi (y := -(((k : ℤ) - m : ℤ) / N) / 1)
          rw [hw, expi, Complex.exp_eq_one_iff] at h1
          obtain ⟨n, hn⟩ := h1
          have h6 : (-(((k : ℤ) - m : ℤ) / N) : ℝ) = n := by
            have h7 : ((2 * π * -(((k : ℤ) - m : ℤ) / N) : ℝ) : ℂ) * Complex.I =
                ((2 * π * n : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
            have h8 := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h7)
            exact mul_left_cancel₀ (by positivity) h8
          have h9 : ((m - k : ℤ) : ℝ) = ((n * N : ℤ) : ℝ) := by
            push_cast; rw [← h6]; push_cast; field_simp; ring
          have h10 : (m : ℤ) - k = n * N := by exact_mod_cast h9
          have hk' := mem_range.1 hk
          have hm' := mem_range.1 hm
          rcases lt_trichotomy n 0 with h11 | h11 | h11
          · nlinarith
          · subst h11; omega
          · nlinarith
        have h5 := geom_sum_mul w N
        rw [hw1, sub_self] at h5
        rw [(mul_eq_zero.1 h5).resolve_right (sub_ne_zero.2 hw2), mul_zero]
    have h5 : ((∑ j ∈ range N, ‖∑ k ∈ range N, expi (k * (t - j / N))‖ ^ 2 : ℝ) : ℂ) = ((N * N : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp only [h3]
      rw [sum_comm]
      calc _ = ∑ k ∈ range N, ∑ m ∈ range N, if m = k then (N : ℂ) else 0 := by
            refine sum_congr rfl fun k hk => ?_
            rw [sum_comm]
            exact sum_congr rfl fun m hm => h4 k hk m hm
        _ = ∑ _k ∈ range N, (N : ℂ) := sum_congr rfl fun k hk => by rw [sum_ite_eq', if_pos hk]
        _ = _ := by simp
    exact Complex.ofReal_injective h5
  rw [h2]; field_simp

/-- A lower bound for the `L^p` norm of the Fejér kernel. -/
theorem lintegral_fejer_rpow_ge {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal ((N / 4) ^ p / (6 * N)) ≤ ∫⁻ t, ‖fejer N t‖ₑ ^ p ∂circ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / (6 * N)), ENNReal.ofReal ((N / 4) ^ p) ≤ ‖fejer N t‖ₑ ^ p := by
    intro t ht
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le)
    rw [fejer_eq N hN, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 : (N : ℝ) / 2 ≤ ‖∑ k ∈ range N, expi (k * t)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.re_sum]
      have h3 : ∀ k ∈ range N, (1 / 2 : ℝ) ≤ (expi (k * t)).re := by
        intro k hk
        have hk' : (k : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hk).le
        have h4 : (k : ℝ) * t ≤ 1 / 6 := by
          calc (k : ℝ) * t ≤ N * (1 / (6 * N)) := by gcongr; exacts [ht.1.le, ht.2]
            _ = 1 / 6 := by field_simp
        have h5 : 0 ≤ (k : ℝ) * t := mul_nonneg (Nat.cast_nonneg k) ht.1.le
        rw [expi, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
        have hpi := Real.pi_pos
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
        nlinarith
      calc (N : ℝ) / 2 = ∑ _ ∈ range N, (1 / 2 : ℝ) := by simp; ring
        _ ≤ _ := sum_le_sum h3
    calc (N : ℝ) / 4 = (N : ℝ)⁻¹ * (N / 2) ^ 2 := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hsub : Set.Ioc (0 : ℝ) (1 / (6 * N)) ⊆ Set.Ioc 0 1 := by
    refine Set.Ioc_subset_Ioc_right ?_
    rw [div_le_one (by positivity)]; linarith
  calc ENNReal.ofReal ((N / 4) ^ p / (6 * N))
      = ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / (6 * N)), ENNReal.ofReal ((N / 4) ^ p) := by
        rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (1 / (6 * N)), ‖fejer N t‖ₑ ^ p :=
        setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall h1)
    _ ≤ _ := lintegral_mono_set hsub

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The inequality for the constants that results from the test functions. -/
theorem LowerFin.test {q : ℝ≥0∞} {p : ℝ} {L : ℝ≥0} (h : LowerFin X q p L) (hp : 0 < p) [Nontrivial X]
    {N : ℕ} (hN : 0 < N) :
    seqNorm q (fun _ : Fin N => ENNReal.ofReal ((N / 4) ^ p / (6 * N)) ^ (1 / p)) ≤ L * N := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_norm_eq X zero_le_one
  -- the coefficients
  set c : ℤ → X := fun m => expi (-((m : ℝ) * (((m + N) / (2 * N) : ℤ) : ℝ) / N)) •
    (tri N (m - 2 * N * ((m + N) / (2 * N))) : ℂ) • x with hc
  set S : Finset ℤ := Ico (-N : ℤ) (2 * N * N - N) with hS
  set a : Fin N → ℤ := fun j => 2 * N * j - N with ha
  set b : Fin N → ℤ := fun j => 2 * N * j + N with hb
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  have hdiv : ∀ (j : Fin N) (m : ℤ), m ∈ Ico (a j) (b j) → (m + N) / (2 * N) = j := by
    intro j m hm
    rw [mem_Ico] at hm
    refine Int.ediv_eq_iff_of_pos (by omega) |>.2 ⟨?_, ?_⟩ <;> · simp only [ha, hb] at hm; nlinarith
  have hd : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun m h1 h2 => hij ?_
    have := (hdiv i m h1).symm.trans (hdiv j m h2)
    exact Fin.ext (by exact_mod_cast this)
  have hsub : ∀ j, Ico (a j) (b j) ⊆ S := by
    intro j m hm
    have hj : (j : ℤ) + 1 ≤ N := by have := j.2; omega
    rw [mem_Ico] at hm
    simp only [ha, hb] at hm
    rw [hS, mem_Ico]
    constructor <;> nlinarith [hm.1, hm.2, (Nat.cast_nonneg (j : ℕ) : (0 : ℤ) ≤ ((j : ℕ) : ℤ))]
  have hunion : S = univ.biUnion fun j : Fin N => Ico (a j) (b j) := by
    refine Subset.antisymm (fun m hm => ?_) (biUnion_subset.2 fun j _ => hsub j)
    rw [hS, mem_Ico] at hm
    have h0 : 0 ≤ (m + N) / (2 * N) := Int.ediv_nonneg (by omega) (by omega)
    have h1 : (m + N) / (2 * N) < N := Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)
    refine mem_biUnion.2 ⟨⟨((m + N) / (2 * N)).toNat, by omega⟩, mem_univ _, ?_⟩
    have h2 := Int.emod_nonneg (m + N) (by omega : (2 * N : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (m + N) (by omega : (0 : ℤ) < 2 * N)
    have h4 := Int.emod_add_mul_ediv (m + N) (2 * N)
    simp only [ha, hb, mem_Ico]
    rw [Int.toNat_of_nonneg h0]
    constructor <;> linarith
  -- the parts are modulated translates of the Fejér kernel
  have hpart : ∀ (j : Fin N) t, trigPoly (Ico (a j) (b j)) c t =
      expi ((2 * N * j : ℤ) * t) • (fejer N (t - (j : ℕ) / N) • x) := by
    intro j t
    have e1 : fejer N (t - (j : ℕ) / N) • x = ∑ n ∈ Ico (-N : ℤ) N, (expi (n * (t - (j : ℕ) / N)) * (tri N n : ℂ)) • x := by
      rw [← sum_smul, fejer, trigPoly]
      congr 1
      refine (sum_subset (Ico_subset_Icc_self) fun n hn hn' => ?_).symm
      have : n = N := by simp only [mem_Icc, mem_Ico] at hn hn'; omega
      subst this
      rw [tri_eq_zero hN (by simp)]; simp
    rw [e1, smul_sum, trigPoly]
    refine (sum_nbij' (fun n : ℤ => n + 2 * N * j) (fun m => m - 2 * N * j) ?_ ?_ ?_ ?_ ?_).symm
    · intro n hn; simp only [ha, hb, mem_Ico] at hn ⊢; constructor <;> linarith
    · intro n hn; simp only [ha, hb, mem_Ico] at hn ⊢; constructor <;> linarith
    · intro n _; simp
    · intro n _; simp
    · intro n hn
      have hm : n + 2 * N * j ∈ Ico (a j) (b j) := by
        simp only [ha, hb, mem_Ico] at hn ⊢; constructor <;> linarith
      simp only [hc]
      rw [hdiv j _ hm, smul_smul, smul_smul, smul_smul, add_sub_cancel_right]
      congr 1
      rw [← mul_assoc, ← expi_add, ← expi_add]
      congr 1
      have e2 : ((n + 2 * N * j : ℤ) : ℝ) * t + -(((n + 2 * N * j : ℤ) : ℝ) * ((j : ℕ) : ℤ) / N) =
          ((2 * N * j : ℤ) : ℝ) * t + n * (t - (j : ℕ) / N) + ((-(2 * j * j) : ℤ) : ℝ) := by
        push_cast; field_simp; ring
      rw [e2, expi_add_intCast]
  have h1 := h N a b hd S c
  have hnorm : circleNorm p (trigPoly S c) ≤ N := by
    refine circleNorm_le_bound hp (bd_trigPoly _ _).meas fun t => ?_
    have e1 : trigPoly S c t = ∑ j : Fin N, trigPoly (Ico (a j) (b j)) c t := by
      rw [trigPoly, hunion, sum_biUnion fun i _ j _ hij => hd i j hij]; rfl
    rw [← ofReal_norm, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [e1, ← sum_norm_fejer_translates hN t, ← Fin.sum_univ_eq_sum_range (fun j => ‖fejer N (t - j / N)‖)]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [hpart, norm_smul, norm_expi, one_mul, norm_smul, hx, mul_one]
  refine le_trans (seqNorm_mono fun j => ?_) (h1.trans (mul_le_mul_right hnorm _))
  rw [inter_eq_right.2 (hsub j)]
  have hcont : Continuous (fejer N) := continuous_trigPoly _ _
  have h2 : circleNorm p (trigPoly (Ico (a j) (b j)) c) = circleNorm p fun t => fejer N (t - (j : ℕ) / N) := by
    refine circleNorm_congr hp (bd_trigPoly _ _).meas
      (hcont.comp (continuous_id.sub continuous_const)).stronglyMeasurable fun t => ?_
    rw [hpart, norm_smul, norm_expi, one_mul, norm_smul, hx, mul_one]
  have hm : StronglyMeasurable fun t => fejer N (t - (j : ℕ) / N) :=
    (hcont.comp (continuous_id.sub continuous_const)).stronglyMeasurable
  rw [h2, one_div, ENNReal.rpow_inv_le_iff hp, circleNorm_rpow hp hm]
  have hper : Function.Periodic (fun t => ‖fejer N t‖ₑ ^ p) 1 := fun t => by
    have : fejer N (t + 1) = fejer N t := trigPoly_periodic _ _ t
    simp only [this]
  refine (lintegral_fejer_rpow_ge hN hp).trans (le_of_eq ?_)
  exact (lintegral_circ_sub_right hper _).symm

/-- **Lower decompositions of a nonzero space require `q ≥ p`.** -/
theorem LowerFin.exponent_ge {q : ℝ≥0∞} {p : ℝ} {L : ℝ≥0} (h : LowerFin X q p L) (hq : q ≠ 0) (hp : 0 < p)
    [Nontrivial X] : ENNReal.ofReal p ≤ q := by
  by_contra hcon
  rw [not_le] at hcon
  have hqt : q ≠ ⊤ := ne_top_of_lt hcon
  set s := q.toReal with hs
  have hs0 : 0 < s := ENNReal.toReal_pos hq hqt
  have hsp : s < p := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hp, hs, ENNReal.ofReal_toReal hqt]; exact hcon
  have hδ : 0 < 1 / s - 1 / p := sub_pos.2 (one_div_lt_one_div_of_lt hs0 hsp)
  -- the inequality in real numbers
  have h1 : ∀ N : ℕ, 0 < N → (N : ℝ) ^ (1 / s - 1 / p) ≤ 4 * 6 ^ (1 / p) * L := by
    intro N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 := h.test hp hN
    rw [seqNorm_of_ne_top hqt, tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul _ s, mul_one_div_cancel hs0.ne',
      ENNReal.rpow_one, ← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hN',
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    have e1 : ((N / 4 : ℝ) ^ p / (6 * N)) ^ (1 / p) = N / 4 / (6 ^ (1 / p) * N ^ (1 / p)) := by
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp.ne', Real.rpow_one, Real.mul_rpow (by positivity) (by positivity)]
    rw [e1] at h2
    rw [Real.rpow_sub hN', div_le_iff₀ (by positivity)]
    have h3 : (N : ℝ) ^ (1 / s) * (N / 4 / (6 ^ (1 / p) * N ^ (1 / p))) =
        N * ((N : ℝ) ^ (1 / s) / (4 * 6 ^ (1 / p) * N ^ (1 / p))) := by field_simp
    rw [h3, mul_comm (L : ℝ)] at h2
    have h4 := le_of_mul_le_mul_left h2 hN'
    rw [div_le_iff₀ (by positivity)] at h4
    linarith
  have h2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / s - 1 / p)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, h3, h4⟩ := ((h2.eventually_gt_atTop (4 * 6 ^ (1 / p) * (L : ℝ))).and
    (Filter.eventually_gt_atTop 0)).exists
  exact absurd (h1 N h4) (not_le.2 h3)

end

end IntervalDecompositionExtrapolation
