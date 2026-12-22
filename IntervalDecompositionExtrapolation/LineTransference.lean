import IntervalDecompositionExtrapolation.Decompositions

/-!
# From the circle to the line and back

Riemann sums, dilated windows and dominated convergence, which connect the norms of the parts of a
function on the line with the norms of the parts of trigonometric polynomials.  The limits are those of
`unconditional-stein-umd-and-fourier-decompositions-lean`; here they are used for norms in `[0, ∞]` and
for families of norms in `ℓ^q`, `0 < q ≤ ∞`.
-/

open Finset MeasureTheory Filter
open scoped Real Topology ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Elementary estimates -/

theorem norm_expi_sub_le (a b : ℝ) : ‖expi a - expi b‖ ≤ 2 * π * |a - b| := by
  rw [norm_expi_sub_expi, abs_sub_comm]
  exact norm_one_sub_expi_le _

section vector
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The inverse Fourier transform of the restriction of `g` to the set `J`. -/
noncomputable def linePart (J : Set ℝ) (g : ℝ → X) (x : ℝ) : X := ∫ ξ in J, expi (x * ξ) • g ξ

/-- The `p`-th power of the norm in `L^p` of the circle, as a real number. -/
noncomputable def circlePow (p : ℝ) (f : ℝ → X) : ℝ := ∫ t, ‖f t‖ ^ p ∂circ

/-- The `p`-th power of the norm in `L^p` of the line, as a real number. -/
noncomputable def linePow (p : ℝ) (f : ℝ → X) : ℝ := ∫ x, ‖f x‖ ^ p

theorem summation_by_parts (w : ℂ) (u : ℕ → X) (N : ℕ) :
    (1 - w) • ∑ k ∈ range N, w ^ k • u k =
      u 0 - w ^ N • u N + ∑ k ∈ range N, w ^ (k + 1) • (u (k + 1) - u k) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, sum_range_succ, smul_add, ih, pow_succ]
      module

theorem norm_geometric_sum_le {w : ℂ} (hw : ‖w‖ = 1) {u : ℕ → X} {B D : ℝ} (hB : ∀ k, ‖u k‖ ≤ B)
    (hD : ∀ k, ‖u (k + 1) - u k‖ ≤ D) (N : ℕ) :
    ‖1 - w‖ * ‖∑ k ∈ range N, w ^ k • u k‖ ≤ 2 * B + N * D := by
  rw [← norm_smul, summation_by_parts]
  have h1 : ‖u 0 - w ^ N • u N‖ ≤ 2 * B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_pow, hw, one_pow, one_mul]
    linarith [hB 0, hB N]
  have h2 : ‖∑ k ∈ range N, w ^ (k + 1) • (u (k + 1) - u k)‖ ≤ N * D := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun k _ => ?_).trans (le_of_eq (by rw [sum_const, card_range, nsmul_eq_mul]))
    rw [norm_smul, norm_pow, hw, one_pow, one_mul]
    exact hD k
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### Riemann sums -/

theorem sum_Ico_eq_range (a : ℤ) (N : ℕ) {A : Type*} [AddCommMonoid A] (F : ℤ → A) :
    ∑ n ∈ Ico a (a + N), F n = ∑ k ∈ range N, F (a + k) := by
  refine sum_nbij' (fun m => (m - a).toNat) (fun k : ℕ => a + (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro n hn; simp only [mem_range, mem_Ico] at hn ⊢; omega
  · intro n hn; simp only [mem_Ico] at hn; omega
  · intro n _; simp
  · intro n hn; simp only [mem_Ico] at hn; congr 1; omega

/-- The coefficients of the trigonometric polynomial that samples `g` on the lattice `M⁻¹ ℤ`. -/
noncomputable def sample (g : ℝ → X) (M : ℕ) (n : ℤ) : X := ((M : ℂ)⁻¹) • g (n / M)

/-- The integers `n` with `n / M` in `[a, b)`. -/
noncomputable def latticeIco (a b : ℝ) (M : ℕ) : Finset ℤ := Ico ⌈M * a⌉ ⌈M * b⌉

theorem mem_latticeIco {a b : ℝ} {M : ℕ} (hM : 0 < M) (n : ℤ) :
    n ∈ latticeIco a b M ↔ (n / M : ℝ) ∈ Set.Ico a b := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [latticeIco, mem_Ico, Int.ceil_le, Int.lt_ceil, Set.mem_Ico, le_div_iff₀ hM', div_lt_iff₀ hM',
    mul_comm a, mul_comm b]

/-- Bounded Lipschitz functions. -/
structure BddLip (g : ℝ → X) (B K : ℝ) : Prop where
  bound : ∀ ξ, ‖g ξ‖ ≤ B
  lip : ∀ ξ η, ‖g ξ - g η‖ ≤ K * |ξ - η|

section riemann
variable {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K)
include hg

theorem BddLip.nonneg : 0 ≤ B ∧ 0 ≤ K := by
  refine ⟨(norm_nonneg _).trans (hg.bound 0), ?_⟩
  have := (norm_nonneg _).trans (hg.lip 1 0)
  simpa using this

theorem BddLip.continuous : Continuous g := by
  have h : LipschitzWith K.toNNReal g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hg.nonneg.2]
    exact hg.lip x y
  exact h.continuous

/-- The sampled sums written as sums over an initial segment. -/
theorem trigPoly_sample {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    ∃ (A : ℤ) (N : ℕ), (A : ℝ) = ⌈M * a⌉ ∧ (A + N : ℝ) = ⌈M * b⌉ ∧ (N : ℝ) ≤ M * (b - a) + 1 ∧
      trigPoly (latticeIco a b M) (sample g M) (x / M) = expi (A * (x / M)) • ((M : ℂ)⁻¹ •
        ∑ k ∈ range N, expi (x / M) ^ k • g ((A + k) / M)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : ⌈M * a⌉ ≤ ⌈M * b⌉ := Int.ceil_le_ceil (by gcongr)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌈M * b⌉ = ⌈M * a⌉ + N := ⟨(⌈M * b⌉ - ⌈M * a⌉).toNat, by omega⟩
  have hN' : (⌈M * a⌉ + N : ℝ) = ⌈M * b⌉ := by rw [hN]; push_cast; ring
  refine ⟨⌈M * a⌉, N, rfl, hN', ?_, ?_⟩
  · have h2 := Int.ceil_lt_add_one (M * b)
    have h3 := Int.le_ceil (M * a)
    linarith
  · rw [trigPoly, latticeIco, hN, sum_Ico_eq_range, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h4 : expi ((⌈M * a⌉ + k : ℤ) * (x / M)) = expi (⌈M * a⌉ * (x / M)) * expi (x / M) ^ k := by
      rw [← expi_natCast_mul, ← expi_add]
      congr 1
      push_cast
      ring
    have h5 : ((⌈M * a⌉ + (k : ℤ) : ℤ) : ℝ) / M = (⌈M * a⌉ + k) / M := by push_cast; ring
    rw [h4, sample, h5, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- The constant of the uniform decay of the sampled sums. -/
theorem norm_trigPoly_sample_le {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : |x| ≤ M / 2) :
    (1 + |x|) * ‖trigPoly (latticeIco a b M) (sample g M) (x / M)‖ ≤
      (2 * B + K) * (b - a + 1) + 2 * B := by
  obtain ⟨hB, hK⟩ := hg.nonneg
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨A, N, -, -, hN, hT⟩ := trigPoly_sample hg hab hM x
  set T := ∑ k ∈ range N, expi (x / M) ^ k • g ((A + k) / M) with hTdef
  have hn : ‖trigPoly (latticeIco a b M) (sample g M) (x / M)‖ = (M : ℝ)⁻¹ * ‖T‖ := by
    rw [hT, norm_smul, norm_expi, one_mul, norm_smul, norm_inv, Complex.norm_natCast]
  have hN2 : (N : ℝ) ≤ M * (b - a + 1) := by nlinarith
  have h1 : ‖T‖ ≤ M * (b - a + 1) * B := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ => B) fun k _ => ?_).trans ?_
    · rw [norm_smul, norm_pow, norm_expi, one_pow, one_mul]
      exact hg.bound _
    · rw [sum_const, card_range, nsmul_eq_mul]
      gcongr
  have h2 : ‖1 - expi (x / M)‖ * ‖T‖ ≤ 2 * B + N * (K / M) := by
    refine norm_geometric_sum_le (norm_expi _) (u := fun k : ℕ => g ((A + k) / M))
      (fun k => hg.bound _) (fun k => ?_) N
    refine (hg.lip _ _).trans (le_of_eq ?_)
    have : ((A + (k + 1 : ℕ)) / M - (A + k) / M : ℝ) = 1 / M := by push_cast; field_simp; ring
    rw [this, abs_of_pos (by positivity)]
    ring
  have h3 : 4 * |x / M| ≤ ‖1 - expi (x / M)‖ := by
    refine le_norm_one_sub_expi ?_
    rw [abs_div, abs_of_pos hM', div_le_iff₀ hM']
    linarith
  have h4 : N * (K / M) ≤ (b - a + 1) * K := by
    calc N * (K / M) ≤ M * (b - a + 1) * (K / M) := by gcongr
      _ = _ := by field_simp
  have h5 : 4 * (|x| * ((M : ℝ)⁻¹ * ‖T‖)) ≤ 2 * B + (b - a + 1) * K := by
    have h6 := mul_le_mul_of_nonneg_right h3 (norm_nonneg T)
    rw [abs_div, abs_of_pos hM'] at h6
    calc 4 * (|x| * ((M : ℝ)⁻¹ * ‖T‖)) = 4 * (|x| / M) * ‖T‖ := by ring
      _ ≤ _ := by linarith
  have h7 : (M : ℝ)⁻¹ * ‖T‖ ≤ (b - a + 1) * B := by
    calc (M : ℝ)⁻¹ * ‖T‖ ≤ (M : ℝ)⁻¹ * (M * (b - a + 1) * B) := by gcongr
      _ = _ := by field_simp
  rw [hn, add_mul, one_mul]
  have h8 : 0 ≤ |x| * ((M : ℝ)⁻¹ * ‖T‖) := by positivity
  have h9 : 0 ≤ (b - a + 1) * K := mul_nonneg (by linarith) hK
  have h10 : 0 ≤ (b - a + 1) * B := mul_nonneg (by linarith) hB
  linarith

variable [CompleteSpace X]

/-- Convergence of the Riemann sums, with a rate. -/
theorem norm_riemann_sub_le {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 0 < M) (x : ℝ) :
    ‖trigPoly (latticeIco a b M) (sample g M) (x / M) - linePart (Set.Ico a b) g x‖ ≤
      ((2 * π * |x| * B + K) * (b - a + 1) + 2 * B) / M := by
  obtain ⟨hB, hK⟩ := hg.nonneg
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨A, N, hA, hAN, hN, hT⟩ := trigPoly_sample hg hab hM x
  let G : ℝ → X := fun ξ => expi (x * ξ) • g ξ
  set KG := 2 * π * |x| * B + K with hKG
  have hKG0 : 0 ≤ KG := by have := Real.pi_pos; positivity
  have hGB : ∀ ξ, ‖G ξ‖ ≤ B := fun ξ => by
    simp only [G]; rw [norm_smul, norm_expi, one_mul]; exact hg.bound ξ
  have hGL : ∀ ξ η, ‖G ξ - G η‖ ≤ KG * |ξ - η| := fun ξ η => by
    have h1 : G ξ - G η = (expi (x * ξ) - expi (x * η)) • g ξ + expi (x * η) • (g ξ - g η) := by
      simp only [G]; module
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_expi, one_mul, hKG, add_mul]
    refine add_le_add ?_ (hg.lip _ _)
    calc ‖expi (x * ξ) - expi (x * η)‖ * ‖g ξ‖ ≤ (2 * π * |x * ξ - x * η|) * B :=
          mul_le_mul (norm_expi_sub_le _ _) (hg.bound _) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← mul_sub, abs_mul]; ring
  have hGc : Continuous G := by
    have h1 := continuous_expi
    have h2 := hg.continuous
    simp only [G]
    fun_prop
  have hGi : ∀ c d : ℝ, IntervalIntegrable G volume c d := fun c d => hGc.intervalIntegrable c d
  let y : ℕ → ℝ := fun k => (A + k) / M
  have hy : ∀ k, y (k + 1) = y k + 1 / M := fun k => by simp only [y]; push_cast; ring
  have hT2 : trigPoly (latticeIco a b M) (sample g M) (x / M) = ∑ k ∈ range N, (M : ℝ)⁻¹ • G (y k) := by
    rw [hT, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have h1 : expi (x * y k) = expi (A * (x / M)) * expi (x / M) ^ k := by
      rw [← expi_natCast_mul, ← expi_add]
      congr 1
      simp only [y]
      field_simp
    simp only [G]
    rw [h1, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have hterm : ∀ k, ‖(M : ℝ)⁻¹ • G (y k) - ∫ ξ in y k..y (k + 1), G ξ‖ ≤ KG * (1 / M) * (1 / M) := by
    intro k
    have h1 : (M : ℝ)⁻¹ • G (y k) = ∫ _ in y k..y (k + 1), G (y k) := by
      rw [intervalIntegral.integral_const, hy]
      congr 1
      ring
    rw [h1, ← intervalIntegral.integral_sub (by simp) (hGi _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := KG * (1 / M)) fun ξ hξ => ?_).trans
      (le_of_eq ?_)
    · refine (hGL _ _).trans ?_
      gcongr
      rw [hy, Set.uIoc_of_le (by have : (0 : ℝ) < 1 / M := by positivity
                                 linarith)] at hξ
      rw [abs_le]
      constructor <;> linarith [hξ.1, hξ.2, (by positivity : (0 : ℝ) < 1 / M)]
    · rw [hy, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hsum : ‖trigPoly (latticeIco a b M) (sample g M) (x / M) - ∫ ξ in y 0..y N, G ξ‖ ≤
      N * (KG * (1 / M) * (1 / M)) := by
    rw [hT2, ← intervalIntegral.sum_integral_adjacent_intervals fun k _ => hGi _ _, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
  have hend : ‖(∫ ξ in y 0..y N, G ξ) - ∫ ξ in a..b, G ξ‖ ≤ 2 * B / M := by
    rw [intervalIntegral.integral_interval_sub_interval_comm (hGi _ _) (hGi _ _) (hGi _ _)]
    have hy0 : |a - y 0| ≤ 1 / M := by
      have h1 := Int.ceil_lt_add_one (M * a)
      have h2 := Int.le_ceil (M * a)
      rw [← hA] at h1 h2
      have h3 : y 0 - a = (A - M * a) / M := by simp only [y]; field_simp; push_cast; ring
      rw [abs_sub_comm, h3, abs_of_nonneg (div_nonneg (by linarith) hM'.le)]
      gcongr
      linarith
    have hyN : |b - y N| ≤ 1 / M := by
      have h1 := Int.ceil_lt_add_one (M * b)
      have h2 := Int.le_ceil (M * b)
      rw [← hAN] at h1 h2
      have h3 : y N - b = (A + N - M * b) / M := by simp only [y]; field_simp
      rw [abs_sub_comm, h3, abs_of_nonneg (div_nonneg (by linarith) hM'.le)]
      gcongr
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y 0) (b := a) (f := G) (C := B)
      fun ξ _ => hGB ξ
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := y N) (b := b) (f := G) (C := B)
      fun ξ _ => hGB ξ
    refine (norm_sub_le _ _).trans ?_
    have h3 : B * |a - y 0| ≤ B * (1 / M) := by gcongr
    have h4 : B * |b - y N| ≤ B * (1 / M) := by gcongr
    calc _ ≤ B * (1 / M) + B * (1 / M) := by linarith
      _ = _ := by ring
  have hF : linePart (Set.Ico a b) g x = ∫ ξ in a..b, G ξ := by
    rw [linePart, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  rw [hF]
  have hN2 : (N : ℝ) ≤ M * (b - a + 1) := by nlinarith
  calc _ ≤ ‖trigPoly (latticeIco a b M) (sample g M) (x / M) - ∫ ξ in y 0..y N, G ξ‖ +
        ‖(∫ ξ in y 0..y N, G ξ) - ∫ ξ in a..b, G ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ M * (b - a + 1) * (KG * (1 / M) * (1 / M)) + 2 * B / M := by
        refine add_le_add (hsum.trans ?_) hend
        gcongr
    _ = _ := by field_simp

theorem tendsto_riemann {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    Tendsto (fun M : ℕ => trigPoly (latticeIco a b M) (sample g M) (x / M)) atTop
      (𝓝 (linePart (Set.Ico a b) g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun M => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun M hM => norm_riemann_sub_le hg hab hM x⟩) ?_
  exact tendsto_const_div_atTop_nhds_zero_nat _

/-- The decay of the inverse Fourier transform of a restricted Lipschitz function. -/
theorem norm_linePart_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    (1 + |x|) * ‖linePart (Set.Ico a b) g x‖ ≤ (2 * B + K) * (b - a + 1) + 2 * B := by
  refine le_of_tendsto (((tendsto_riemann hg hab x).norm).const_mul (1 + |x|)) ?_
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * |x| + 1)
  refine eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
  have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : 0 < M := by
    have : (0 : ℝ) < M := by linarith [abs_nonneg x]
    exact_mod_cast this
  exact norm_trigPoly_sample_le hg hab h2 (by linarith)

end riemann

/-! ### Integrals over the circle and over long intervals -/

theorem circlePow_nonneg (p : ℝ) (f : ℝ → X) : 0 ≤ circlePow p f := integral_nonneg fun t => by positivity

theorem linePow_nonneg (p : ℝ) (f : ℝ → X) : 0 ≤ linePow p f := integral_nonneg fun t => by positivity

theorem circlePow_eq_scaled (p : ℝ) (S : Finset ℤ) (c : ℤ → X) {M : ℕ} (hM : 0 < M) :
    M * circlePow p (trigPoly S c) =
      ∫ x in Set.Ioc (-(M / 2 : ℝ)) (M / 2), ‖trigPoly S c (x / M)‖ ^ p := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hper : Function.Periodic (fun t => ‖trigPoly S c t‖ ^ p) 1 := fun t => by
    simp only [trigPoly_periodic S c t]
  have h1 := hper.intervalIntegral_add_eq 0 (-(1 / 2))
  rw [zero_add] at h1
  have h2 : circlePow p (trigPoly S c) = ∫ t in (0 : ℝ)..1, ‖trigPoly S c t‖ ^ p := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    rfl
  have h3 := intervalIntegral.integral_comp_div (a := -(M / 2 : ℝ)) (b := M / 2)
    (fun t => ‖trigPoly S c t‖ ^ p) hM'.ne'
  rw [← intervalIntegral.integral_of_le (by linarith : -(M / 2 : ℝ) ≤ M / 2), h3, h2, h1, smul_eq_mul]
  congr 2
  · field_simp
  · field_simp; norm_num

/-- **The basic limit.** The scaled powers of the norms on the circle converge to the power of the norm on
the line. -/
theorem tendsto_circlePow [CompleteSpace X] {p : ℝ} (hp : 1 < p) {g : ℝ → X} {B K : ℝ}
    (hg : BddLip g B K) (a b : ℝ) :
    Tendsto (fun M : ℕ => M * circlePow p (trigPoly (latticeIco a b M) (sample g M))) atTop
      (𝓝 (linePow p (linePart (Set.Ico a b) g))) := by
  have hp0 : 0 < p := by linarith
  rcases lt_or_ge b a with hba | hab
  · have h1 : ∀ M : ℕ, latticeIco a b M = ∅ := fun M => by
      rw [latticeIco, Ico_eq_empty_of_le]
      exact Int.ceil_le_ceil (by gcongr)
    have h2 : linePow p (linePart (Set.Ico a b) g) = 0 := by
      simp [linePow, linePart, Set.Ico_eq_empty_of_le hba.le, Real.zero_rpow hp0.ne']
    rw [h2]
    refine tendsto_const_nhds.congr fun M => ?_
    simp [h1, circlePow, trigPoly, Real.zero_rpow hp0.ne']
  set C := (2 * B + K) * (b - a + 1) + 2 * B with hC
  have hC0 : 0 ≤ C := by
    have := hg.nonneg
    have h1 : 0 ≤ b - a + 1 := by linarith
    have h2 := this.1
    have h3 := this.2
    positivity
  let Φ : ℕ → ℝ → ℝ := fun M => (Set.Ioc (-(M / 2 : ℝ)) (M / 2)).indicator
    fun x => ‖trigPoly (latticeIco a b M) (sample g M) (x / M)‖ ^ p
  have hlim : Tendsto (fun M : ℕ => ∫ x, Φ M x) atTop (𝓝 (∫ x, ‖linePart (Set.Ico a b) g x‖ ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => C ^ p * (1 + ‖x‖) ^ (-p)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun M => ?_
      refine AEStronglyMeasurable.indicator (Continuous.aestronglyMeasurable ?_) measurableSet_Ioc
      exact (((continuous_trigPoly _ _).comp (continuous_id.div_const _)).norm).rpow_const
        fun x => Or.inr hp0.le
    · refine eventually_atTop.mpr ⟨1, fun M hM => Eventually.of_forall fun x => ?_⟩
      have hx0 : 0 < 1 + ‖x‖ := by positivity
      by_cases hx : x ∈ Set.Ioc (-(M / 2 : ℝ)) (M / 2)
      · simp only [Φ, Set.indicator_of_mem hx]
        rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx0.le, ← div_eq_mul_inv,
          ← Real.div_rpow hC0 hx0.le]
        gcongr
        rw [le_div_iff₀ hx0, mul_comm]
        exact norm_trigPoly_sample_le hg hab hM (abs_le.mpr ⟨hx.1.le, hx.2⟩)
      · simp only [Φ, Set.indicator_of_notMem hx, norm_zero]
        positivity
    · exact (integrable_one_add_norm (by simpa using hp)).const_mul _
    · refine Eventually.of_forall fun x => ?_
      have h1 := (tendsto_riemann hg hab x).norm.rpow_const (p := p) (Or.inr hp0.le)
      refine h1.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (2 * |x| + 1)
      refine eventually_atTop.mpr ⟨M₀, fun M hM => ?_⟩
      have h2 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
      have hx : x ∈ Set.Ioc (-(M / 2 : ℝ)) (M / 2) := by
        have h3 := neg_abs_le x
        have h4 := le_abs_self x
        exact ⟨by linarith, by linarith⟩
      simp only [Φ, Set.indicator_of_mem hx]
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun M hM => ?_⟩)
  simp only [Φ]
  rw [circlePow_eq_scaled p _ _ hM, ← integral_indicator measurableSet_Ioc]

/-! ### From the circle to the line -/

theorem exists_bddLip {g : ℝ → X} (h1 : ContDiff ℝ (⊤ : ℕ∞) g) (h2 : HasCompactSupport g) :
    ∃ B K : ℝ, BddLip g B K := by
  obtain ⟨B, hB⟩ := h2.exists_bound_of_continuous h1.continuous
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) h2 h1 (by simp)
  refine ⟨B, K, hB, fun ξ η => ?_⟩
  have := hK.dist_le_mul ξ η
  rwa [dist_eq_norm, Real.dist_eq] at this

theorem exists_support_Ico {g : ℝ → X} (h2 : HasCompactSupport g) :
    ∃ R : ℝ, ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R := by
  obtain ⟨R, hR⟩ := h2.isBounded.subset_ball (0 : ℝ)
  refine ⟨R, fun ξ hξ => ?_⟩
  have h3 := hR (subset_tsupport g hξ)
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h3
  exact ⟨h3.1.le, h3.2⟩

theorem linePart_univ {g : ℝ → X} {R : ℝ} (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) :
    linePart Set.univ g = linePart (Set.Ico (-R) R) g := by
  funext x
  rw [linePart, linePart, setIntegral_univ]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
  have : g ξ = 0 := by
    by_contra h
    exact hξ (hR ξ h)
  rw [this, smul_zero]

/-- The frequencies in `[-R, R)` at which the sample does not vanish. -/
noncomputable def sampleSupport (g : ℝ → X) (R : ℝ) (M : ℕ) : Finset ℤ :=
  haveI := Classical.decPred fun n : ℤ => g (n / M) ≠ 0
  (latticeIco (-R) R M).filter fun n => g (n / M) ≠ 0

theorem trigPoly_sampleSupport {g : ℝ → X} {R : ℝ} (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) {M : ℕ}
    (hM : 0 < M) :
    trigPoly (sampleSupport g R M) (sample g M) = trigPoly (latticeIco (-R) R M) (sample g M) ∧
      ∀ a b : ℝ, trigPoly (sampleSupport g R M ∩ latticeIco a b M) (sample g M) =
        trigPoly (latticeIco a b M) (sample g M) := by
  classical
  have h1 : ∀ n, n ∉ sampleSupport g R M → sample g M n = 0 := fun n hn => by
    have h2 : g (n / M) = 0 := by
      by_contra h
      refine hn ?_
      simp only [sampleSupport, mem_filter]
      exact ⟨(mem_latticeIco hM n).mpr (hR _ h), h⟩
    rw [sample, h2, smul_zero]
  refine ⟨trigPoly_subset ?_ fun n _ hn => h1 n hn, fun a b => trigPoly_subset inter_subset_right
    fun n hn hn' => h1 n fun h => hn' (mem_inter.mpr ⟨h, hn⟩)⟩
  intro n hn
  simp only [sampleSupport, mem_filter] at hn
  exact hn.1

theorem disjoint_lattice {a b a' b' : ℝ} (h : Disjoint (Set.Ico a b) (Set.Ico a' b')) {M : ℕ}
    (hM : 0 < M) : Disjoint (latticeIco a b M) (latticeIco a' b' M) := by
  rw [disjoint_left]
  intro n h1 h2
  rw [mem_latticeIco hM] at h1 h2
  exact Set.disjoint_left.mp h h1 h2

end vector

/-! ### The window -/

/-- A fixed smooth bump function supported in `[-1/4, 1/4]`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The window, the inverse Fourier transform of the bump function. -/
noncomputable def window (y : ℝ) : ℂ := ∫ ξ, expi (y * ξ) * (bump ξ : ℂ)

theorem bump_eq_zero {ξ : ℝ} (h : 1 / 4 ≤ |ξ|) : bump ξ = 0 := by
  refine bump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero]
  exact h

theorem integrable_bump : Integrable (fun ξ : ℝ => (bump ξ : ℂ)) :=
  (Complex.continuous_ofReal.comp bump.continuous).integrable_of_hasCompactSupport
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero)

theorem continuous_window : Continuous window := by
  refine continuous_of_dominated (bound := fun ξ => ‖(bump ξ : ℂ)‖) (fun y => ?_) (fun y => ?_)
    integrable_bump.norm ?_
  · exact ((continuous_expi.comp (continuous_const.mul continuous_id)).mul
      (Complex.continuous_ofReal.comp bump.continuous)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by rw [norm_mul, norm_expi, one_mul]
  · refine Eventually.of_forall fun ξ => ?_
    exact (continuous_expi.comp (continuous_id.mul continuous_const)).mul continuous_const

theorem window_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (1 + |y|) * ‖window y‖ ≤ C := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun ξ : ℝ => (bump ξ : ℂ) :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have h2 : HasCompactSupport fun ξ : ℝ => (bump ξ : ℂ) :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨B, K, hg⟩ := exists_bddLip h1 h2
  have h3 : ∀ y, window y = linePart (Set.Ico (-1) 1) (fun ξ : ℝ => (bump ξ : ℂ)) y := fun y => by
    rw [linePart, window]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_).symm
    have : (1 / 4 : ℝ) ≤ |ξ| := by
      by_contra h
      rw [not_le, abs_lt] at h
      exact hξ ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [bump_eq_zero this, Complex.ofReal_zero, mul_zero]
  have h4 := fun y => norm_linePart_le hg (by norm_num : (-1 : ℝ) ≤ 1) y
  refine ⟨_, (by positivity : (0 : ℝ) ≤ (1 + |(0 : ℝ)|) * ‖window 0‖).trans
    ((h3 0 ▸ h4 0)), fun y => ?_⟩
  rw [h3 y]
  exact h4 y

theorem window_zero_ne : window 0 ≠ 0 := by
  have h1 : window 0 = ((∫ ξ, bump ξ : ℝ) : ℂ) := by
    rw [window, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp [expi_zero]
  rw [h1, Complex.ofReal_ne_zero]
  exact bump.integral_pos.ne'

section weight
variable {p : ℝ} (hp : 1 < p)
include hp

theorem window_rpow_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖window y‖ ^ p ≤ C * (1 + ‖y‖) ^ (-p) := by
  obtain ⟨C, hC, h⟩ := window_decay
  refine ⟨C ^ p, by positivity, fun y => ?_⟩
  have hy : 0 < 1 + ‖y‖ := by positivity
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, ← Real.div_rpow hC hy.le]
  gcongr
  rw [le_div_iff₀ hy, mul_comm]
  exact h y

theorem continuous_window_rpow : Continuous fun y => ‖window y‖ ^ p :=
  continuous_window.norm.rpow_const fun _ => Or.inr (by linarith)

theorem integrable_window_rpow : Integrable fun y => ‖window y‖ ^ p := by
  obtain ⟨C, -, h⟩ := window_rpow_le hp
  refine ((integrable_one_add_norm (r := p) (by simpa using hp)).const_mul C).mono'
    (continuous_window_rpow hp).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact h y

theorem integral_window_rpow_pos : 0 < ∫ y, ‖window y‖ ^ p := by
  rw [integral_pos_iff_support_of_nonneg (fun y => by positivity) (integrable_window_rpow hp)]
  refine (continuous_window_rpow hp).isOpen_support.measure_pos volume ⟨0, ?_⟩
  rw [Function.mem_support]
  have := norm_pos_iff.mpr window_zero_ne
  positivity

/-- **Averages of a periodic function against a dilated weight.** -/
theorem tendsto_weight_average {w : ℝ → ℝ} (hwc : Continuous w) (hw0 : ∀ y, 0 ≤ w y) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∀ y, w y ≤ C * (1 + ‖y‖) ^ (-p)) {H : ℝ → ℝ} (hH : Continuous H)
    (hper : Function.Periodic H 1) {D : ℝ} (hD : ∀ t, |H t| ≤ D) :
    Tendsto (fun N : ℕ => ∫ y, w y * H (N * y)) atTop (𝓝 ((∫ y, w y) * ∫ t, H t ∂circ)) := by
  have hwi : Integrable w := by
    refine ((integrable_one_add_norm (r := p) (by simpa using hp)).const_mul C).mono'
      hwc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hw0 y)]
    exact hw y
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hHm : ∀ {α : Type} [MeasurableSpace α] (ν : Measure α) (φ : α → ℝ) (v : α → ℝ), Integrable v ν →
      Measurable φ → Integrable (fun x => v x * H (φ x)) ν := fun ν φ v hv hφ =>
    hv.mul_bdd (c := D) (hH.measurable.comp hφ).aestronglyMeasurable
      (Eventually.of_forall fun x => hD _)
  -- the comparison function
  let F : ℕ → ℝ × ℝ → ℝ := fun N z => (w (z.2 + z.1 / N) - w z.2) * H (N * z.2 + z.1)
  have hbd : ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ y : ℝ,
      w (y + s / N) ≤ C * 2 ^ p * (1 + ‖y‖) ^ (-p) := by
    intro N hN s hs y
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    refine (hw _).trans ?_
    rw [mul_assoc]
    gcongr
    have h1 : 0 < 1 + ‖y‖ := by positivity
    have h2 : 0 < 1 + ‖y + s / N‖ := by positivity
    have h3 : 1 + ‖y‖ ≤ 2 * (1 + ‖y + s / N‖) := by
      have h4 : ‖y‖ ≤ ‖y + s / N‖ + ‖s / N‖ := by
        have := norm_sub_le (y + s / N) (s / N)
        rwa [add_sub_cancel_right] at this
      have h5 : ‖s / N‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (by have := hs.1; positivity), div_le_one (by linarith)]
        linarith [hs.2]
      linarith [norm_nonneg (y + s / N)]
    rw [Real.rpow_neg h2.le, Real.rpow_neg h1.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow h2.le (by norm_num)]
    gcongr
    linarith
  have hlim : Tendsto (fun N : ℕ => ∫ z, F N z ∂circ.prod volume) atTop
      (𝓝 (∫ _ : ℝ × ℝ, (0 : ℝ) ∂circ.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => (C * 2 ^ p + C) * D * (1 + ‖z.2‖) ^ (-p)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
      simp only [F]
      fun_prop
    · refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      have h1 : ∀ᵐ z ∂circ.prod (volume : Measure ℝ), z.1 ∈ Set.Ioc (0 : ℝ) 1 := by
        have h2 : ∀ᵐ s ∂circ, s ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_fst.ae h2
      filter_upwards [h1] with z hz
      simp only [F]
      rw [norm_mul]
      have h3 : ‖w (z.2 + z.1 / N) - w z.2‖ ≤ (C * 2 ^ p + C) * (1 + ‖z.2‖) ^ (-p) := by
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_of_nonneg (hw0 _), Real.norm_of_nonneg (hw0 _), add_mul]
        exact add_le_add (hbd N hN _ hz _) (hw _)
      calc _ ≤ (C * 2 ^ p + C) * (1 + ‖z.2‖) ^ (-p) * D := by
            gcongr
            exact hD _
        _ = _ := by ring
    · have h1 : Integrable (fun y : ℝ => (C * 2 ^ p + C) * D * (1 + ‖y‖) ^ (-p)) :=
        (integrable_one_add_norm (by simpa using hp)).const_mul _
      exact h1.comp_snd circ
    · refine Eventually.of_forall fun z => ?_
      have h1 : Tendsto (fun N : ℕ => w (z.2 + z.1 / N) - w z.2) atTop (𝓝 0) := by
        have h2 : Tendsto (fun N : ℕ => z.2 + z.1 / N) atTop (𝓝 (z.2 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
        have h3 := ((hwc.tendsto _).comp h2).sub_const (w z.2)
        simpa using h3
      exact bdd_le_mul_tendsto_zero' D (Eventually.of_forall fun N => hD _) h1 |>.congr fun N => mul_comm _ _
  have hperint : ∀ x : ℝ, ∫ s, H (x + s) ∂circ = ∫ s, H s ∂circ := fun x => by
    have h1 := hper.intervalIntegral_add_eq x 0
    rw [zero_add] at h1
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) H x
    rw [add_zero, h1] at h2
    simp only [circ]
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    exact h2
  have heq : ∀ N : ℕ, 1 ≤ N → ∫ z, F N z ∂circ.prod volume =
      (∫ y, w y * H (N * y)) - (∫ y, w y) * ∫ t, H t ∂circ := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have i2 : Integrable (fun z : ℝ × ℝ => w z.2 * H (N * z.2 + z.1)) (circ.prod volume) :=
      hHm _ (fun z : ℝ × ℝ => N * z.2 + z.1) _ (hwi.comp_snd circ) (by fun_prop)
    have i1' : AEStronglyMeasurable (fun z : ℝ × ℝ => w (z.2 + z.1 / N) * H (N * z.2 + z.1))
        (circ.prod volume) := Continuous.aestronglyMeasurable (by fun_prop)
    have s1 : ∀ s : ℝ, ∫ y, w (y + s / N) * H (N * y + s) = ∫ y, w y * H (N * y) := fun s => by
      rw [← integral_add_right_eq_self (fun y => w y * H (N * y)) (s / N)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      congr 2
      field_simp
    have i1 : Integrable (fun z : ℝ × ℝ => w (z.2 + z.1 / N) * H (N * z.2 + z.1)) (circ.prod volume) := by
      rw [integrable_prod_iff i1']
      refine ⟨Eventually.of_forall fun s => ?_, ?_⟩
      · exact hHm _ (fun y : ℝ => N * y + s) _ (hwi.comp_add_right (s / N)) (by fun_prop)
      · have s2 : ∀ s : ℝ, ∫ y, ‖w (y + s / N) * H (N * y + s)‖ = ∫ y, ‖w y * H (N * y)‖ := fun s => by
          rw [← integral_add_right_eq_self (fun y => ‖w y * H (N * y)‖) (s / N)]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only
          congr 3
          field_simp
        simp only [s2]
        exact integrable_const _
    have h1 : ∫ z, F N z ∂circ.prod volume =
        ∫ z : ℝ × ℝ, w (z.2 + z.1 / N) * H (N * z.2 + z.1) ∂circ.prod volume -
          ∫ z : ℝ × ℝ, w z.2 * H (N * z.2 + z.1) ∂circ.prod volume := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [F]
      ring
    rw [h1, integral_prod _ i1, integral_prod_symm _ i2]
    simp only [s1]
    have h3 : ∫ _ : ℝ, (∫ y, w y * H (N * y)) ∂circ = ∫ y, w y * H (N * y) := by simp
    have h4 : ∀ y : ℝ, ∫ s, w y * H (N * y + s) ∂circ = w y * ∫ t, H t ∂circ := fun y => by
      rw [integral_const_mul, hperint]
    have h5 : ∫ y, (∫ s, w y * H (N * y + s) ∂circ) = (∫ y, w y) * ∫ t, H t ∂circ := by
      simp only [h4]
      exact integral_mul_const _ _
    rw [h3, h5]
  rw [integral_zero] at hlim
  have h2 := hlim.add_const ((∫ y, w y) * ∫ t, H t ∂circ)
  rw [zero_add] at h2
  refine h2.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  rw [heq N hN, sub_add_cancel]

/-- Averages of a periodic function against the power of the dilated window. -/
theorem tendsto_window_average {H : ℝ → ℝ} (hH : Continuous H) (hper : Function.Periodic H 1) {D : ℝ}
    (hD : ∀ t, |H t| ≤ D) :
    Tendsto (fun N : ℕ => ∫ y, ‖window y‖ ^ p * H (N * y)) atTop
      (𝓝 ((∫ y, ‖window y‖ ^ p) * ∫ t, H t ∂circ)) := by
  obtain ⟨C, hC, hw⟩ := window_rpow_le hp
  exact tendsto_weight_average hp (continuous_window_rpow hp) (fun y => by positivity) hC hw hH hper hD

end weight

/-! ### From the line to the circle -/

section back
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The sum of narrow bumps at the frequencies of a trigonometric polynomial. -/
noncomputable def bumpSum (S : Finset ℤ) (c : ℤ → X) (N : ℕ) (ξ : ℝ) : X :=
  ∑ n ∈ S, ((N * bump (N * (ξ - n)) : ℝ) : ℂ) • c n

theorem contDiff_bumpSum (S : Finset ℤ) (c : ℤ → X) (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bumpSum S c N) := by
  unfold bumpSum
  refine ContDiff.sum fun n _ => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun ξ : ℝ => (N : ℝ) * bump (N * (ξ - n)) :=
    contDiff_const.mul (bump.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  exact (Complex.ofRealCLM.contDiff.comp h1).smul contDiff_const

theorem bump_scaled_eq_zero {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ} {n : ℤ} (h : 1 / 4 ≤ |ξ - n|) :
    bump (N * (ξ - n)) = 0 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine bump_eq_zero ?_
  rw [abs_mul, abs_of_pos (by linarith)]
  nlinarith

theorem bumpSum_eq_zero {S : Finset ℤ} {c : ℤ → X} {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ}
    (h : ∀ n ∈ S, 1 / 4 ≤ |ξ - n|) : bumpSum S c N ξ = 0 := by
  refine sum_eq_zero fun n hn => ?_
  rw [bump_scaled_eq_zero hN (h n hn), mul_zero, Complex.ofReal_zero, zero_smul]

theorem hasCompactSupport_bumpSum (S : Finset ℤ) (c : ℤ → X) {N : ℕ} (hN : 1 ≤ N) :
    HasCompactSupport (bumpSum S c N) := by
  obtain ⟨R, hR⟩ := S.exists_le (α := ℤ) |>.imp fun R hR => hR
  obtain ⟨R', hR'⟩ := S.exists_ge (α := ℤ) |>.imp fun R hR => hR
  refine HasCompactSupport.intro (K := Set.Icc (R' - 1 : ℝ) (R + 1)) isCompact_Icc fun ξ hξ => ?_
  refine bumpSum_eq_zero hN fun n hn => ?_
  by_contra hc
  rw [not_le, abs_lt] at hc
  have h1 : (n : ℝ) ≤ R := by exact_mod_cast hR n hn
  have h2 : (R' : ℝ) ≤ n := by exact_mod_cast hR' n hn
  exact hξ ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- The contribution of a single bump. -/
theorem integral_bump_scaled {N : ℕ} (hN : 1 ≤ N) (n : ℤ) (x : ℝ) :
    ∫ ξ, expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ) = expi (n * x) * window (x / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let Φ : ℝ → ℂ := fun u => expi (x / N * u) * (bump u : ℂ)
  have h1 : ∀ ξ : ℝ, expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ) =
      (N : ℂ) * expi (n * x) * Φ (N * (ξ - n)) := by
    intro ξ
    have h2 : expi (x * ξ) = expi (n * x) * expi (x / N * (N * (ξ - n))) := by
      rw [← expi_add]
      congr 1
      field_simp
      ring
    simp only [Φ]
    rw [h2]
    push_cast
    ring
  simp only [h1]
  rw [integral_const_mul, integral_sub_right_eq_self (fun ξ => Φ (N * ξ)) (n : ℝ),
    Measure.integral_comp_mul_left, abs_of_pos (by positivity), window]
  simp only [Φ, Complex.real_smul]
  have hN2 : (N : ℂ) ≠ 0 := by exact_mod_cast hN'.ne'
  rw [Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← mul_assoc, mul_comm (N : ℂ), mul_assoc (expi _), mul_inv_cancel₀ hN2, mul_one]

theorem integrable_bump_scaled (N : ℕ) (n : ℤ) (x : ℝ) (hN : 1 ≤ N) :
    Integrable fun ξ => expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · have h1 := continuous_expi
    have h2 : Continuous (bump : ℝ → ℝ) := bump.continuous
    fun_prop
  · refine HasCompactSupport.intro (K := Set.Icc (n - 1 : ℝ) (n + 1)) isCompact_Icc fun ξ hξ => ?_
    rw [bump_scaled_eq_zero hN, mul_zero, Complex.ofReal_zero, mul_zero]
    by_contra hc
    rw [not_le, abs_lt] at hc
    exact hξ ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- The parts of the sum of bumps are products of the window with the parts of the polynomial. -/
theorem linePart_bumpSum [CompleteSpace X] (S : Finset ℤ) (c : ℤ → X) {N : ℕ} (hN : 1 ≤ N) {J : Set ℝ}
    (I : Finset ℤ) (h1 : ∀ n ∈ S, n ∈ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∈ J)
    (h2 : ∀ n ∈ S, n ∉ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∉ J) (x : ℝ) :
    linePart J (bumpSum S c N) x = window (x / N) • trigPoly (S ∩ I) c x := by
  have h3 : ∀ ξ, expi (x * ξ) • bumpSum S c N ξ =
      ∑ n ∈ S, (expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ)) • c n := fun ξ => by
    simp only [bumpSum, smul_sum, smul_smul]
  have hz : ∀ (ξ : ℝ) (n : ℤ), 1 / 4 ≤ |ξ - n| →
      expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ) = 0 := fun ξ n h => by
    rw [bump_scaled_eq_zero hN h, mul_zero, Complex.ofReal_zero, mul_zero]
  simp only [linePart, h3]
  rw [integral_finsetSum _ fun n _ => ((integrable_bump_scaled N n x hN).integrableOn).smul_const _]
  have h4 : ∀ n ∈ S, ∫ ξ in J, (expi (x * ξ) * ((N * bump (N * (ξ - n)) : ℝ) : ℂ)) • c n =
      if n ∈ I then window (x / N) • (expi (n * x) • c n) else 0 := by
    intro n hn
    rw [integral_smul_const]
    split_ifs with hI
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_bump_scaled hN, smul_smul, mul_comm]
      intro ξ hξ
      refine hz ξ n ?_
      by_contra hc
      exact hξ (h1 n hn hI ξ (not_le.mp hc))
    · rw [setIntegral_eq_zero_of_forall_eq_zero, zero_smul]
      intro ξ hξ
      refine hz ξ n ?_
      by_contra hc
      exact h2 n hn hI ξ (not_le.mp hc) hξ
  rw [sum_congr rfl h4, ← sum_filter, filter_mem_eq_inter, trigPoly, smul_sum]

variable [CompleteSpace X] {p : ℝ}

/-- The scaled powers of the norms on the line converge to a multiple of those on the circle. -/
theorem tendsto_linePow_bumpSum (hp : 1 < p) (S : Finset ℤ) (c : ℤ → X) {J : Set ℝ}
    (I : Finset ℤ) (h1 : ∀ n ∈ S, n ∈ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∈ J)
    (h2 : ∀ n ∈ S, n ∉ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∉ J) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * linePow p (linePart J (bumpSum S c N))) atTop
      (𝓝 ((∫ y, ‖window y‖ ^ p) * circlePow p (trigPoly (S ∩ I) c))) := by
  have hp0 : 0 < p := by linarith
  set f := trigPoly (S ∩ I) c with hf
  have hfc : Continuous f := continuous_trigPoly _ _
  have hlim := tendsto_window_average hp (H := fun t => ‖f t‖ ^ p)
    (hfc.norm.rpow_const fun _ => Or.inr hp0.le)
    (fun t => by simp only [hf, trigPoly_periodic _ c t]) (D := (∑ n ∈ S ∩ I, ‖c n‖) ^ p)
    (fun t => by
      rw [abs_of_nonneg (by positivity)]
      gcongr
      exact norm_trigPoly_le _ _ t)
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ∀ x, ‖linePart J (bumpSum S c N) x‖ ^ p = ‖window (x / N)‖ ^ p * ‖f x‖ ^ p := fun x => by
    rw [linePart_bumpSum S c hN I h1 h2, norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  simp only [linePow, h3]
  have h4 := Measure.integral_comp_mul_left (fun x => ‖window (x / N)‖ ^ p * ‖f x‖ ^ p) (N : ℝ)
  rw [abs_of_pos (by positivity), smul_eq_mul] at h4
  rw [← h4]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [mul_div_cancel_left₀ _ hN'.ne']

end back

/-! ### Norms in `[0, ∞]` -/

section norms
variable {X : Type*} [NormedAddCommGroup X]

/-- The norm in `L^p` of the line, with values in `[0, ∞]`. -/
noncomputable def lineNorm (p : ℝ) (f : ℝ → X) : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal p) volume

theorem lineNorm_zero (p : ℝ) : lineNorm p (0 : ℝ → X) = 0 := by simp [lineNorm]

theorem eLpNorm_eq_ofReal {p : ℝ} (hp : 0 < p) {μ : Measure ℝ} {f : ℝ → X}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simpa using hp) (by simp), ENNReal.toReal_ofReal hp.le, one_div]

theorem memLp_of_decay {p : ℝ} (hp : 1 < p) {f : ℝ → X} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (h : ∀ x, (1 + |x|) * ‖f x‖ ≤ C) : MemLp f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  have hC : 0 ≤ C := le_trans (by positivity) (h 0)
  rw [← integrable_norm_rpow_iff hf (by simpa using hp0) (by simp), ENNReal.toReal_ofReal hp0.le]
  refine ((integrable_one_add_norm (r := p) (by simpa using hp)).const_mul (C ^ p)).mono'
    ((hf.norm.aemeasurable.pow_const p).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have hx : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg hx.le, ← div_eq_mul_inv, ← Real.div_rpow hC hx.le]
  gcongr
  rw [le_div_iff₀ hx, mul_comm]
  exact h x

theorem Bd.memLp {p : ℝ} {f : ℝ → X} (hf : Bd f) : MemLp f (ENNReal.ofReal p) circ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact MemLp.of_bound hf.meas.aestronglyMeasurable C (Eventually.of_forall hC)

theorem circleNorm_eq_ofReal {p : ℝ} (hp : 0 < p) {f : ℝ → X} (hf : Bd f) :
    circleNorm p f = ENNReal.ofReal (circlePow p f ^ (1 / p)) := eLpNorm_eq_ofReal hp hf.memLp

theorem tendsto_seqNorm {κ : Type*} [Fintype κ] {q : ℝ≥0∞} (hq : q ≠ 0) {u : ℕ → κ → ℝ≥0∞} {v : κ → ℝ≥0∞}
    (h : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (v k))) :
    Tendsto (fun n => seqNorm q (u n)) atTop (𝓝 (seqNorm q v)) := by
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [seqNorm_top, ← Finset.sup_univ_eq_iSup]
    exact Filter.Tendsto.finset_sup_nhds_apply fun k _ => h k
  · simp only [seqNorm_of_ne_top hqt, tsum_fintype]
    refine (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_finsetSum _ fun k _ => ?_)
    exact (ENNReal.continuous_rpow_const.tendsto _).comp (h k)

theorem ofReal_scaled {p m x : ℝ} (hp : 0 < p) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    ENNReal.ofReal ((m * x) ^ (1 / p)) = ENNReal.ofReal m ^ (1 / p) * ENNReal.ofReal (x ^ (1 / p)) := by
  rw [Real.mul_rpow hm hx, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hm (by positivity)]

end norms

section limits
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : ℝ}

theorem BddLip.continuous_linePart {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (a b : ℝ) :
    Continuous (linePart (Set.Ico a b) g) := by
  unfold linePart
  refine continuous_of_dominated (bound := fun _ => B) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
  · exact (((continuous_expi.comp (continuous_const.mul continuous_id)).smul hg.continuous)).aestronglyMeasurable
  · exact Eventually.of_forall fun ξ => by rw [norm_smul, norm_expi, one_mul]; exact hg.bound ξ
  · exact Eventually.of_forall fun ξ =>
      (continuous_expi.comp (continuous_id.mul continuous_const)).smul continuous_const

variable [CompleteSpace X]

/-- The decay of the parts, uniformly for the subintervals of `[-R, R)`. -/
theorem BddLip.decay {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a b : ℝ, -R ≤ a → b ≤ R → ∀ x, (1 + |x|) * ‖linePart (Set.Ico a b) g x‖ ≤ C := by
  obtain ⟨hB, hK⟩ := hg.nonneg
  have hC : 0 ≤ (2 * B + K) * (2 * |R| + 1) + 2 * B := by positivity
  refine ⟨_, hC, fun a b ha hb x => ?_⟩
  rcases lt_or_ge b a with hba | hab
  · have : linePart (Set.Ico a b) g x = 0 := by simp [linePart, Set.Ico_eq_empty_of_le hba.le]
    rw [this, norm_zero, mul_zero]; exact hC
  · refine (norm_linePart_le hg hab x).trans ?_
    have := le_abs_self R
    gcongr
    linarith

theorem BddLip.memLp_linePart (hp : 1 < p) {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (a b : ℝ) :
    MemLp (linePart (Set.Ico a b) g) (ENNReal.ofReal p) volume := by
  obtain ⟨C, -, hC⟩ := hg.decay (max (-a) b)
  exact memLp_of_decay hp (hg.continuous_linePart a b).aestronglyMeasurable
    (hC a b (by linarith [le_max_left (-a) b]) (le_max_right _ _))

/-- The norms of the sampled sums on the circle converge to the norm on the line. -/
theorem tendsto_circleNorm (hp : 1 < p) {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (a b : ℝ) :
    Tendsto (fun M : ℕ => ENNReal.ofReal M ^ (1 / p) * circleNorm p (trigPoly (latticeIco a b M) (sample g M)))
      atTop (𝓝 (lineNorm p (linePart (Set.Ico a b) g))) := by
  have hp0 : 0 < p := by linarith
  rw [lineNorm, eLpNorm_eq_ofReal hp0 (hg.memLp_linePart hp a b)]
  refine (ENNReal.tendsto_ofReal ((tendsto_circlePow hp hg a b).rpow_const (p := 1 / p)
    (Or.inr (by positivity)))).congr fun M => ?_
  rw [ofReal_scaled hp0 (Nat.cast_nonneg M) (circlePow_nonneg _ _), circleNorm_eq_ofReal hp0 (bd_trigPoly _ _)]

/-- The norms of the parts of a sum of narrow bumps converge to a multiple of the norms on the circle. -/
theorem tendsto_lineNorm_bumpSum (hp : 1 < p) (S : Finset ℤ) (c : ℤ → X) {J : Set ℝ}
    (I : Finset ℤ) (h1 : ∀ n ∈ S, n ∈ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∈ J)
    (h2 : ∀ n ∈ S, n ∉ I → ∀ ξ : ℝ, |ξ - n| < 1 / 4 → ξ ∉ J) :
    Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ)⁻¹) ^ (1 / p) * lineNorm p (linePart J (bumpSum S c N))) atTop
      (𝓝 (ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) * circleNorm p (trigPoly (S ∩ I) c))) := by
  have hp0 : 0 < p := by linarith
  have hκ := integral_window_rpow_pos hp
  rw [circleNorm_eq_ofReal hp0 (bd_trigPoly _ _), ← ofReal_scaled hp0 hκ.le (circlePow_nonneg _ _)]
  refine (ENNReal.tendsto_ofReal ((tendsto_linePow_bumpSum hp S c I h1 h2).rpow_const (p := 1 / p)
    (Or.inr (by positivity)))).congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : MemLp (linePart J (bumpSum S c N)) (ENNReal.ofReal p) volume := by
    have e : linePart J (bumpSum S c N) = fun x => window (x / N) • trigPoly (S ∩ I) c x :=
      funext fun x => linePart_bumpSum S c hN I h1 h2 x
    obtain ⟨C, hC, hw⟩ := window_decay
    rw [e]
    refine memLp_of_decay hp (Continuous.aestronglyMeasurable
      ((continuous_window.comp (continuous_id.div_const _)).smul (continuous_trigPoly _ _)))
      (C := N * C * ∑ n ∈ S ∩ I, ‖c n‖) fun x => ?_
    rw [norm_smul, ← mul_assoc]
    refine mul_le_mul ?_ (norm_trigPoly_le _ _ _) (norm_nonneg _) (by positivity)
    have h3 := hw (x / N)
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < N)] at h3
    calc (1 + |x|) * ‖window (x / N)‖ ≤ (N * (1 + |x| / N)) * ‖window (x / N)‖ := by
          gcongr
          rw [mul_add, mul_div_cancel₀ _ (by linarith : (N : ℝ) ≠ 0)]; linarith
      _ ≤ N * C := by rw [mul_assoc]; gcongr
  change _ = ENNReal.ofReal ((N : ℝ)⁻¹) ^ (1 / p) * lineNorm p (linePart J (bumpSum S c N))
  rw [ofReal_scaled hp0 (by positivity) (linePow_nonneg _ _), lineNorm, eLpNorm_eq_ofReal hp0 hm]
  rfl

end limits

/-! ### Finite families of intervals on the line -/

/-- The lower estimate on the line for finite families of disjoint bounded intervals. -/
def LowerLineFin (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ≥0∞) (p : ℝ) (L : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      seqNorm q (fun i => lineNorm p (linePart (Set.Ico (a i) (b i)) g)) ≤ L * lineNorm p (linePart Set.univ g)

/-- The upper estimate on the line for finite families of disjoint bounded intervals which cover the
support of the Fourier transform. -/
def UpperLineFin (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ≥0∞) (p : ℝ) (U : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℝ), (∀ i j, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → (∀ ξ, g ξ ≠ 0 → ∃ i, ξ ∈ Set.Ico (a i) (b i)) →
      lineNorm p (linePart Set.univ g) ≤ U * seqNorm q (fun i => lineNorm p (linePart (Set.Ico (a i) (b i)) g))

section transfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {q : ℝ≥0∞} {p : ℝ}

/-- The lower estimate on the circle implies the one on the line, with the same constant. -/
theorem LowerFin.line (hp : 1 < p) (hq : q ≠ 0) {L : ℝ≥0} (h : LowerFin X q p L) : LowerLineFin X q p L := by
  intro N a b hdis g hg1 hg2
  obtain ⟨B, K, hg⟩ := exists_bddLip hg1 hg2
  obtain ⟨R, hR⟩ := exists_support_Ico hg2
  rw [linePart_univ hR]
  refine le_of_tendsto_of_tendsto (tendsto_seqNorm hq fun i => tendsto_circleNorm hp hg (a i) (b i))
    (ENNReal.Tendsto.const_mul (tendsto_circleNorm hp hg (-R) R) (Or.inr ENNReal.coe_ne_top))
    (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
  obtain ⟨s1, s2⟩ := trigPoly_sampleSupport hR hM
  have h1 := h N (fun i => ⌈M * a i⌉) (fun i => ⌈M * b i⌉)
    (fun i j hij => disjoint_lattice (hdis i j hij) hM) (sampleSupport g R M) (sample g M)
  rw [s1] at h1
  have h2 : ∀ i, trigPoly (sampleSupport g R M ∩ Ico ⌈M * a i⌉ ⌈M * b i⌉) (sample g M) =
      trigPoly (latticeIco (a i) (b i) M) (sample g M) := fun i => s2 _ _
  simp only [h2] at h1
  simp only
  rw [seqNorm_const_mul hq, mul_left_comm]
  gcongr

/-- The upper estimate on the circle implies the one on the line, with the same constant. -/
theorem UpperFin.line (hp : 1 < p) (hq : q ≠ 0) {U : ℝ≥0} (h : UpperFin X q p U) : UpperLineFin X q p U := by
  classical
  intro N a b hdis g hg1 hg2 hcov
  obtain ⟨B, K, hg⟩ := exists_bddLip hg1 hg2
  obtain ⟨R, hR⟩ := exists_support_Ico hg2
  rw [linePart_univ hR]
  refine le_of_tendsto_of_tendsto (tendsto_circleNorm hp hg (-R) R)
    (ENNReal.Tendsto.const_mul (tendsto_seqNorm hq fun i => tendsto_circleNorm hp hg (a i) (b i))
      (Or.inr ENNReal.coe_ne_top)) (eventually_atTop.2 ⟨1, fun M hM => ?_⟩)
  obtain ⟨s1, s2⟩ := trigPoly_sampleSupport hR hM
  have h1 := h N (fun i => ⌈M * a i⌉) (fun i => ⌈M * b i⌉)
    (fun i j hij => disjoint_lattice (hdis i j hij) hM) (sampleSupport g R M) (sample g M)
    (fun n hn => by
      simp only [sampleSupport, mem_filter] at hn
      obtain ⟨i, hi⟩ := hcov _ hn.2
      exact ⟨i, (mem_latticeIco hM n).mpr hi⟩)
  rw [s1] at h1
  have h2 : ∀ i, trigPoly (sampleSupport g R M ∩ Ico ⌈M * a i⌉ ⌈M * b i⌉) (sample g M) =
      trigPoly (latticeIco (a i) (b i) M) (sample g M) := fun i => s2 _ _
  simp only [h2] at h1
  simp only
  rw [seqNorm_const_mul hq, mul_left_comm]
  gcongr

end transfer

end IntervalDecompositionExtrapolation
