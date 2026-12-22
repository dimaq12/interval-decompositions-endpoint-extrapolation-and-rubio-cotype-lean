import IntervalDecompositionExtrapolation.Circle

/-!
# Dyadic means, the sharp function and the inequality of Fefferman and Stein

All maximal functions are taken over the finitely many dyadic levels `0, …, N`; the estimates are
uniform in `N`.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Layer-cake formulas -/

theorem lintegral_Ioo_rpow {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ σ in Set.Ioo 0 x, ENNReal.ofReal (σ ^ (a - 1)) = ENNReal.ofReal (x ^ a / a) := by
  have h1 : IntegrableOn (fun σ : ℝ => σ ^ (a - 1)) (Set.Ioc 0 x) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal h1]
  · rw [← intervalIntegral.integral_of_le hx, integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow ha.ne']
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    exact Real.rpow_nonneg hσ.1.le _

theorem lintegral_Ici_rpow {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    ∫⁻ σ in Set.Ici x, ENNReal.ofReal (σ ^ (-a - 1)) = ENNReal.ofReal (x ^ (-a) / a) := by
  have h1 : IntegrableOn (fun σ : ℝ => σ ^ (-a - 1)) (Set.Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hx
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal h1]
  · rw [integral_Ioi_rpow_of_lt (by linarith) hx]
    congr 1
    rw [show -a - 1 + 1 = -a by ring, neg_div_neg_eq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with σ hσ
    exact Real.rpow_nonneg (hx.le.trans (le_of_lt hσ)) _

theorem measurable_ofReal_rpow (b : ℝ) : Measurable fun σ : ℝ => ENNReal.ofReal (σ ^ b) := by fun_prop

/-- Integration of the upper truncations over all levels. -/
theorem layer_high {a : ℝ} (ha : 0 < a) {G : ℝ → ℝ} (hG : Measurable G) (h0 : ∀ t, 0 ≤ G t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (a - 1)) * ∫⁻ t, {t | σ < G t}.indicator w t ∂circ =
      ∫⁻ t, ENNReal.ofReal (G t ^ a / a) * w t ∂circ := by
  have hms : MeasurableSet {z : ℝ × ℝ | z.1 < G z.2} :=
    measurableSet_lt measurable_fst (hG.comp measurable_snd)
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 ^ (a - 1)) * {t | z.1 < G t}.indicator w z.2 :=
    ((measurable_ofReal_rpow _).comp measurable_fst).mul
      ((hw.comp measurable_snd).indicator hms)
  have h1 : ∀ σ : ℝ, ENNReal.ofReal (σ ^ (a - 1)) * ∫⁻ t, {t | σ < G t}.indicator w t ∂circ =
      ∫⁻ t, ENNReal.ofReal (σ ^ (a - 1)) * {t | σ < G t}.indicator w t ∂circ := fun σ =>
    (lintegral_const_mul _ (hw.indicator (measurableSet_lt measurable_const hG))).symm
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  rw [← lintegral_Ioo_rpow ha (h0 t), ← lintegral_mul_const _ (measurable_ofReal_rpow _),
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun σ => ?_
  by_cases h2 : 0 < σ <;> by_cases h3 : σ < G t <;> simp [Set.indicator, h2, h3]

/-- Integration of the lower truncations over all levels. -/
theorem layer_low {a : ℝ} (ha : 0 < a) {G : ℝ → ℝ} (hG : Measurable G) (h0 : ∀ t, 0 ≤ G t)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (hw0 : ∀ t, G t = 0 → w t = 0) :
    ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (-a - 1)) * ∫⁻ t, {t | G t ≤ σ}.indicator w t ∂circ =
      ∫⁻ t, ENNReal.ofReal (G t ^ (-a) / a) * w t ∂circ := by
  have hms : MeasurableSet {z : ℝ × ℝ | G z.2 ≤ z.1} :=
    measurableSet_le (hG.comp measurable_snd) measurable_fst
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 ^ (-a - 1)) * {t | G t ≤ z.1}.indicator w z.2 :=
    ((measurable_ofReal_rpow _).comp measurable_fst).mul
      ((hw.comp measurable_snd).indicator hms)
  have h1 : ∀ σ : ℝ, ENNReal.ofReal (σ ^ (-a - 1)) * ∫⁻ t, {t | G t ≤ σ}.indicator w t ∂circ =
      ∫⁻ t, ENNReal.ofReal (σ ^ (-a - 1)) * {t | G t ≤ σ}.indicator w t ∂circ := fun σ =>
    (lintegral_const_mul _ (hw.indicator (measurableSet_le hG measurable_const))).symm
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun t => ?_
  rcases (h0 t).eq_or_lt with h | h
  · rw [hw0 t h.symm, mul_zero]
    refine (lintegral_congr fun σ => ?_).trans lintegral_zero
    by_cases h3 : G t ≤ σ <;> simp [Set.indicator, h3, hw0 t h.symm]
  · rw [← lintegral_Ici_rpow ha h, ← lintegral_mul_const _ (measurable_ofReal_rpow _),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun σ => ?_
    by_cases h3 : G t ≤ σ
    · simp [Set.indicator, h3, h.trans_le h3]
    · simp [Set.indicator, h3]

/-- The layer-cake formula for functions with values in `[0, ∞]`. -/
theorem layer {r : ℝ} (hr : 0 < r) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (hfin : ∀ t, G t ≠ ⊤) :
    ∫⁻ t, G t ^ r ∂circ =
      ENNReal.ofReal r * ∫⁻ σ in Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - 1)) *
        circ {t | ENNReal.ofReal σ < G t} := by
  have h1 := layer_high hr hG.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) (w := fun _ => 1)
    measurable_const
  have h2 : ∀ σ ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (σ ^ (r - 1)) * circ {t | ENNReal.ofReal σ < G t} =
      ENNReal.ofReal (σ ^ (r - 1)) *
        ∫⁻ t, {t | σ < (G t).toReal}.indicator (fun _ => 1) t ∂circ := by
    intro σ hσ
    congr 1
    have : {t | ENNReal.ofReal σ < G t} = {t | σ < (G t).toReal} := by
      ext t; exact ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hσ) (hfin t)
    rw [this]
    exact (lintegral_indicator_one (measurableSet_lt measurable_const hG.ennreal_toReal)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, h1, ← lintegral_const_mul]
  · refine lintegral_congr fun t => ?_
    rw [mul_one, ← ENNReal.ofReal_mul hr.le, mul_div_cancel₀ _ hr.ne',
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le, ENNReal.ofReal_toReal (hfin t)]
  · have := hG.ennreal_toReal
    fun_prop

/-! ### Dyadic cells -/

/-- The index of the dyadic interval of length `2⁻ᵏ` that contains `t`. -/
noncomputable def idx (k : ℕ) (t : ℝ) : ℤ := ⌈(2 : ℝ) ^ k * t⌉

/-- The dyadic interval `((j - 1) / 2ᵏ, j / 2ᵏ]`. -/
noncomputable def cell (k : ℕ) (j : ℤ) : Set ℝ := Set.Ioc ((j - 1) / 2 ^ k) (j / 2 ^ k)

theorem mem_cell {k : ℕ} {j : ℤ} {t : ℝ} : t ∈ cell k j ↔ idx k t = j := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  rw [idx, Int.ceil_eq_iff, cell, Set.mem_Ioc, div_lt_iff₀' this, le_div_iff₀' this]

theorem mem_cell_idx (k : ℕ) (t : ℝ) : t ∈ cell k (idx k t) := mem_cell.2 rfl

theorem measurable_idx (k : ℕ) : Measurable (idx k) := by unfold idx; fun_prop

theorem measurableSet_cell (k : ℕ) (j : ℤ) : MeasurableSet (cell k j) := measurableSet_Ioc

theorem idx_congr {i k : ℕ} (hik : i ≤ k) {s t : ℝ} (h : idx k s = idx k t) : idx i s = idx i t := by
  have key : ∀ (u : ℝ) (m : ℤ), idx i u ≤ m ↔ idx k u ≤ m * 2 ^ (k - i) := by
    intro u m
    have h1 : (0 : ℝ) < 2 ^ (k - i) := by positivity
    have h2 : (2 : ℝ) ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add]; congr 1; omega
    rw [idx, idx, Int.ceil_le, Int.ceil_le, h2]
    push_cast
    rw [mul_right_comm, mul_le_mul_iff_left₀ h1]
  exact le_antisymm ((key s _).2 (h ▸ (key t _).1 le_rfl)) ((key t _).2 (h ▸ (key s _).1 le_rfl))

theorem cell_subset {i k : ℕ} (hik : i ≤ k) (t : ℝ) : cell k (idx k t) ⊆ cell i (idx i t) := fun _ hs =>
  mem_cell.2 (idx_congr hik (mem_cell.1 hs))

theorem volume_cell (k : ℕ) (j : ℤ) : volume (cell k j) = (2 ^ k)⁻¹ := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  rw [cell, Real.volume_Ioc, ← sub_div, sub_sub_cancel, one_div, ENNReal.ofReal_inv_of_pos this,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

theorem two_pow_mul_inv (k : ℕ) : (2 : ℝ≥0∞) ^ k * (2 ^ k)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by positivity) (by finiteness)

theorem idx_mem {k : ℕ} {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : idx k t ∈ Icc (1 : ℤ) (2 ^ k) := by
  have : (0 : ℝ) < 2 ^ k := by positivity
  rw [mem_Icc]
  constructor
  · rw [idx, Int.one_le_ceil_iff]; exact mul_pos this ht.1
  · rw [idx, Int.ceil_le]; push_cast; nlinarith [ht.2]

theorem cell_subset_unit {k : ℕ} {j : ℤ} (hj : j ∈ Icc (1 : ℤ) (2 ^ k)) : cell k j ⊆ Set.Ioc 0 1 := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  rw [mem_Icc] at hj
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
  have h2 : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hj.2
  rintro t ⟨h3, h4⟩
  exact ⟨lt_of_le_of_lt (div_nonneg (by linarith) h0.le) h3, h4.trans ((div_le_one h0).2 h2)⟩

theorem unit_eq_biUnion (k : ℕ) : Set.Ioc (0 : ℝ) 1 = ⋃ j ∈ Icc (1 : ℤ) (2 ^ k), cell k j := by
  ext t
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ht => ⟨_, idx_mem ht, mem_cell_idx k t⟩, fun ⟨j, hj, h⟩ => cell_subset_unit hj h⟩

theorem pairwiseDisjoint_cell (k : ℕ) (s : Set ℤ) : s.PairwiseDisjoint (cell k) := by
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun t h1 h2 => hij ?_
  rw [← mem_cell.1 h1, mem_cell.1 h2]

theorem lintegral_circ_cells (k : ℕ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t, G t ∂circ = ∑ j ∈ Icc (1 : ℤ) (2 ^ k), ∫⁻ t in cell k j, G t := by
  rw [circ, unit_eq_biUnion k, lintegral_biUnion_finset (pairwiseDisjoint_cell k _)
    fun _ _ => measurableSet_cell _ _]

theorem setLIntegral_cell_circ {k : ℕ} {j : ℤ} (hj : j ∈ Icc (1 : ℤ) (2 ^ k)) (G : ℝ → ℝ≥0∞) :
    ∫⁻ t in cell k j, G t ∂circ = ∫⁻ t in cell k j, G t := by
  rw [circ, Measure.restrict_restrict (measurableSet_cell k j),
    Set.inter_eq_left.2 (cell_subset_unit hj)]

/-! ### Dyadic means and the maximal function -/

/-- The mean of `h` over the dyadic interval of level `k` that contains `t`. -/
noncomputable def dmean (k : ℕ) (h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := 2 ^ k * ∫⁻ s in cell k (idx k t), h s

theorem measurable_range_sup {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) (N : ℕ) :
    Measurable fun t => (range N).sup fun k => f k t := by
  induction N with
  | zero => simp only [range_zero, Finset.sup_empty]; exact measurable_const
  | succ n ih => simp only [range_add_one, Finset.sup_insert]; exact (hf n).sup ih

theorem dmean_congr {k : ℕ} (h : ℝ → ℝ≥0∞) {s t : ℝ} (hst : idx k s = idx k t) :
    dmean k h s = dmean k h t := by rw [dmean, dmean, hst]

theorem measurable_dmean (k : ℕ) (h : ℝ → ℝ≥0∞) : Measurable (dmean k h) :=
  (measurable_from_top (f := fun j : ℤ => (2 : ℝ≥0∞) ^ k * ∫⁻ s in cell k j, h s)).comp (measurable_idx k)

theorem dmean_mono {k : ℕ} {h g : ℝ → ℝ≥0∞} (hg : ∀ t, h t ≤ g t) (t : ℝ) : dmean k h t ≤ dmean k g t := by
  unfold dmean; gcongr; exact hg _

theorem dmean_const (k : ℕ) (c : ℝ≥0∞) (t : ℝ) : dmean k (fun _ => c) t = c := by
  rw [dmean, setLIntegral_const, volume_cell, mul_comm c, ← mul_assoc, two_pow_mul_inv, one_mul]

theorem dmean_add_const (k : ℕ) (h : ℝ → ℝ≥0∞) (c : ℝ≥0∞) (t : ℝ) :
    dmean k (fun s => h s + c) t = dmean k h t + c := by
  conv_rhs => rw [← dmean_const k c t]
  rw [dmean, dmean, dmean, lintegral_add_right _ measurable_const, mul_add]

theorem dmean_succ_le (k : ℕ) (h : ℝ → ℝ≥0∞) (t : ℝ) : dmean (k + 1) h t ≤ 2 * dmean k h t := by
  rw [dmean, dmean, ← mul_assoc, pow_succ']
  gcongr
  exact cell_subset (Nat.le_succ k) t

theorem dmean_zero {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (h : ℝ → ℝ≥0∞) : dmean 0 h t = ∫⁻ s, h s ∂circ := by
  have h1 := idx_mem (k := 0) ht
  have h2 : idx 0 t = 1 := by simpa using h1
  rw [dmean, h2, cell, circ]
  simp

theorem setLIntegral_dmean (k : ℕ) (j : ℤ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in cell k j, dmean k h t = ∫⁻ t in cell k j, h t := by
  have h1 : ∀ t ∈ cell k j, dmean k h t = 2 ^ k * ∫⁻ s in cell k j, h s := fun t ht => by
    rw [dmean, mem_cell.1 ht]
  rw [setLIntegral_congr_fun (measurableSet_cell k j) h1, setLIntegral_const, volume_cell,
    mul_right_comm, two_pow_mul_inv, one_mul]

/-- Sets that are unions of dyadic intervals of level `k`. -/
def IsLevel (k : ℕ) (A : Set ℝ) : Prop := ∀ s t, idx k s = idx k t → s ∈ A → t ∈ A

theorem IsLevel.measurableSet {k : ℕ} {A : Set ℝ} (hA : IsLevel k A) : MeasurableSet A := by
  have : A = idx k ⁻¹' (idx k '' A) := by
    ext t
    exact ⟨fun h => ⟨t, h, rfl⟩, fun ⟨s, hs, h⟩ => hA s t h hs⟩
  rw [this]
  exact measurable_idx k (MeasurableSpace.measurableSet_top)

theorem lintegral_level {k : ℕ} {A : Set ℝ} (hA : IsLevel k A) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in A, dmean k h t ∂circ = ∫⁻ t in A, h t ∂circ := by
  rw [← lintegral_indicator hA.measurableSet, ← lintegral_indicator hA.measurableSet,
    lintegral_circ_cells k, lintegral_circ_cells k]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : ∃ s ∈ cell k j, s ∈ A
  · obtain ⟨s, hs, hsA⟩ := hj
    have h1 : ∀ t ∈ cell k j, t ∈ A := fun t ht => hA s t ((mem_cell.1 hs).trans (mem_cell.1 ht).symm) hsA
    rw [setLIntegral_congr_fun (measurableSet_cell k j) (g := dmean k h)
        fun t ht => Set.indicator_of_mem (h1 t ht) _,
      setLIntegral_congr_fun (measurableSet_cell k j) (g := h)
        fun t ht => Set.indicator_of_mem (h1 t ht) _, setLIntegral_dmean]
  · push Not at hj
    rw [setLIntegral_congr_fun (measurableSet_cell k j) (g := fun _ => 0)
        fun t ht => Set.indicator_of_notMem (hj t ht) _,
      setLIntegral_congr_fun (measurableSet_cell k j) (g := fun _ => 0)
        fun t ht => Set.indicator_of_notMem (hj t ht) _]

/-- The points at which the dyadic means exceed `l` at level `k` for the first time. -/
def stopSet (h : ℝ → ℝ≥0∞) (l : ℝ≥0∞) (k : ℕ) : Set ℝ := {t | l < dmean k h t ∧ ∀ i < k, dmean i h t ≤ l}

theorem isLevel_stopSet (h : ℝ → ℝ≥0∞) (l : ℝ≥0∞) (k : ℕ) : IsLevel k (stopSet h l k) := by
  rintro s t hst ⟨h1, h2⟩
  refine ⟨dmean_congr h hst ▸ h1, fun i hi => ?_⟩
  rw [← dmean_congr h (idx_congr hi.le hst)]
  exact h2 i hi

theorem stopSet_disjoint (h : ℝ → ℝ≥0∞) (l : ℝ≥0∞) (s : Set ℕ) : s.PairwiseDisjoint (stopSet h l) := by
  intro i _ j _ hij
  refine Set.disjoint_left.2 fun t h1 h2 => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd (h2.2 i h) (not_le.2 h1.1)
  · exact absurd (h1.2 j h) (not_le.2 h2.1)

/-- The dyadic maximal function over the levels `0, …, N`. -/
noncomputable def dmax (N : ℕ) (h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := (range (N + 1)).sup fun k => dmean k h t

theorem lt_dmax_iff {N : ℕ} {h : ℝ → ℝ≥0∞} {t : ℝ} {l : ℝ≥0∞} :
    l < dmax N h t ↔ ∃ k ≤ N, l < dmean k h t := by
  simp only [dmax, Finset.lt_sup_iff, mem_range, Nat.lt_succ_iff]

theorem dmean_le_dmax {N k : ℕ} (hk : k ≤ N) (h : ℝ → ℝ≥0∞) (t : ℝ) : dmean k h t ≤ dmax N h t :=
  Finset.le_sup (f := fun k => dmean k h t) (mem_range.2 (by omega))

theorem measurable_dmax (N : ℕ) (h : ℝ → ℝ≥0∞) : Measurable (dmax N h) :=
  measurable_range_sup (fun k => measurable_dmean k h) _

theorem lt_dmax_eq (N : ℕ) (h : ℝ → ℝ≥0∞) (l : ℝ≥0∞) :
    {t | l < dmax N h t} = ⋃ k ∈ range (N + 1), stopSet h l k := by
  classical
  ext t
  simp only [Set.mem_ofPred_eq, lt_dmax_iff, Set.mem_iUnion, exists_prop, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, hl⟩
    have hex : ∃ k, l < dmean k h t := ⟨k, hl⟩
    exact ⟨Nat.find hex, (Nat.find_min' hex hl).trans hk, Nat.find_spec hex,
      fun i hi => not_lt.1 (Nat.find_min hex hi)⟩
  · rintro ⟨k, hk, h1, -⟩
    exact ⟨k, hk, h1⟩

/-- The weak type estimate for the dyadic maximal function, with constant one. -/
theorem weak_dmax (N : ℕ) (h : ℝ → ℝ≥0∞) (l : ℝ≥0∞) :
    l * circ {t | l < dmax N h t} ≤ ∫⁻ t, h t ∂circ := by
  have hm : ∀ k ∈ range (N + 1), MeasurableSet (stopSet h l k) := fun k _ => (isLevel_stopSet h l k).measurableSet
  rw [lt_dmax_eq, measure_biUnion_finset (stopSet_disjoint h l _) hm, mul_sum]
  calc ∑ k ∈ range (N + 1), l * circ (stopSet h l k)
      ≤ ∑ k ∈ range (N + 1), ∫⁻ t in stopSet h l k, h t ∂circ := by
        refine sum_le_sum fun k hk => ?_
        rw [← lintegral_level (isLevel_stopSet h l k), ← setLIntegral_const]
        exact setLIntegral_mono (measurable_dmean k h) fun t ht => ht.1.le
    _ = ∫⁻ t in ⋃ k ∈ range (N + 1), stopSet h l k, h t ∂circ :=
        (lintegral_biUnion_finset (stopSet_disjoint h l _) hm _).symm
    _ ≤ ∫⁻ t, h t ∂circ := setLIntegral_le_lintegral _ _

/-! ### Mean oscillation -/

section osc
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The mean value of `F` over the dyadic interval of level `k` that contains `t`. -/
noncomputable def avg (k : ℕ) (F : ℝ → X) (t : ℝ) : X := (2 : ℝ) ^ k • ∫ s in cell k (idx k t), F s

/-- The mean oscillation of `F` over the dyadic interval of level `k` that contains `t`. -/
noncomputable def osc (k : ℕ) (F : ℝ → X) (t : ℝ) : ℝ≥0∞ := dmean k (fun s => ‖F s - avg k F t‖ₑ) t

theorem Bd.integrableOn_cell {F : ℝ → X} (hF : Bd F) (k : ℕ) (j : ℤ) : IntegrableOn F (cell k j) := by
  obtain ⟨M, hM⟩ := hF.bound
  refine Measure.integrableOn_of_bounded (M := M) ?_ hF.meas.aestronglyMeasurable
    (Filter.Eventually.of_forall hM)
  rw [volume_cell]
  exact ENNReal.inv_ne_top.2 (by positivity)

theorem avg_congr {k : ℕ} (F : ℝ → X) {s t : ℝ} (hst : idx k s = idx k t) : avg k F s = avg k F t := by
  rw [avg, avg, hst]

theorem osc_congr {k : ℕ} (F : ℝ → X) {s t : ℝ} (hst : idx k s = idx k t) : osc k F s = osc k F t := by
  rw [osc, osc, avg_congr F hst, dmean_congr _ hst]

theorem measurable_osc (k : ℕ) (F : ℝ → X) : Measurable (osc k F) := by
  have : osc k F = (fun j : ℤ => (2 : ℝ≥0∞) ^ k * ∫⁻ s in cell k j,
      ‖F s - (2 : ℝ) ^ k • ∫ s in cell k j, F s‖ₑ) ∘ idx k := rfl
  rw [this]
  exact measurable_from_top.comp (measurable_idx k)

variable [CompleteSpace X]

/-- The distance of a mean value to a vector is at most the mean of the distances. -/
theorem enorm_avg_sub_le {F : ℝ → X} (hF : Bd F) (k : ℕ) (t : ℝ) (v : X) :
    ‖avg k F t - v‖ₑ ≤ dmean k (fun s => ‖F s - v‖ₑ) t := by
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have hv : v = (2 : ℝ) ^ k • ∫ _ in cell k (idx k t), v := by
    rw [setIntegral_const, smul_smul, Measure.real, volume_cell, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, mul_inv_cancel₀ h0.ne', one_smul]
  have h1 : avg k F t - v = (2 : ℝ) ^ k • ∫ s in cell k (idx k t), (F s - v) := by
    rw [integral_sub (hF.integrableOn_cell k _) ((bd_const v).integrableOn_cell k _), smul_sub, ← hv, avg]
  have h2 : ‖(2 : ℝ) ^ k‖ₑ = 2 ^ k := by
    rw [← ofReal_norm, Real.norm_of_nonneg h0.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [h1, eNorm_smul, h2, dmean]
  gcongr
  exact eNorm_integral_le_lintegral_eNorm _

/-- The mean oscillation is at most twice the mean distance to any vector. -/
theorem osc_le {F : ℝ → X} (hF : Bd F) (k : ℕ) (t : ℝ) (v : X) :
    osc k F t ≤ 2 * dmean k (fun s => ‖F s - v‖ₑ) t := by
  have h1 : ∀ s, ‖F s - avg k F t‖ₑ ≤ ‖F s - v‖ₑ + ‖avg k F t - v‖ₑ := fun s => by
    have : F s - avg k F t = (F s - v) - (avg k F t - v) := by abel
    rw [this]; exact eNorm_sub_le
  refine (dmean_mono h1 t).trans ?_
  rw [dmean_add_const, two_mul]
  gcongr
  exact enorm_avg_sub_le hF k t v

theorem osc_add_le {F G : ℝ → X} (hF : Bd F) (hG : Bd G) (k : ℕ) (t : ℝ) :
    osc k (fun s => F s + G s) t ≤ osc k F t + osc k G t := by
  have h1 : avg k (fun s => F s + G s) t = avg k F t + avg k G t := by
    rw [avg, integral_add (hF.integrableOn_cell k _) (hG.integrableOn_cell k _), smul_add]; rfl
  have h2 : Measurable fun s => ‖F s - avg k F t‖ₑ := (hF.sub (bd_const _)).meas.eNorm
  rw [osc, h1, osc, osc, dmean, dmean, dmean, ← mul_add, ← lintegral_add_left h2]
  gcongr with s
  rw [add_sub_add_comm]
  exact eNorm_add_le _ _

/-- The sharp function over the dyadic levels `0, …, N`. -/
noncomputable def sharp (N : ℕ) (F : ℝ → X) (t : ℝ) : ℝ≥0∞ := (range (N + 1)).sup fun k => osc k F t

omit [CompleteSpace X] in
theorem osc_le_sharp {N k : ℕ} (hk : k ≤ N) (F : ℝ → X) (t : ℝ) : osc k F t ≤ sharp N F t :=
  Finset.le_sup (f := fun k => osc k F t) (mem_range.2 (by omega))

omit [CompleteSpace X] in
theorem lt_sharp_iff {N : ℕ} {F : ℝ → X} {t : ℝ} {l : ℝ≥0∞} :
    l < sharp N F t ↔ ∃ k ≤ N, l < osc k F t := by
  simp only [sharp, Finset.lt_sup_iff, mem_range, Nat.lt_succ_iff]

omit [CompleteSpace X] in
theorem measurable_sharp (N : ℕ) (F : ℝ → X) : Measurable (sharp N F) :=
  measurable_range_sup (fun k => measurable_osc k F) _

theorem dmean_rpow_le {p : ℝ} (hp : 1 < p) {h : ℝ → ℝ≥0∞} (hh : Measurable h) (k : ℕ) (t : ℝ) :
    dmean k h t ^ p ≤ dmean k (fun s => h s ^ p) t := by
  have hp0 : 0 < p := by linarith
  have h1 := lintegral_mul_rpow_le (volume.restrict (cell k (idx k t))) hp (w := fun _ => 2 ^ k)
    measurable_const hh
  rw [lintegral_const_mul _ hh, lintegral_const_mul _ (hh.pow_const p), setLIntegral_const, volume_cell,
    two_pow_mul_inv, ENNReal.one_rpow, one_mul] at h1
  exact h1

/-- The weak type `(p, p)` estimate for the sharp function. -/
theorem weak_sharp {p : ℝ} (hp : 1 < p) (N : ℕ) {F : ℝ → X} (hF : Bd F) (l : ℝ≥0∞) :
    l ^ p * circ {t | 2 * l < sharp N F t} ≤ ∫⁻ t, ‖F t‖ₑ ^ p ∂circ := by
  have hp0 : 0 < p := by linarith
  refine le_trans ?_ (weak_dmax N (fun t => ‖F t‖ₑ ^ p) (l ^ p))
  gcongr l ^ p * circ ?_
  intro t ht
  obtain ⟨k, hk, h1⟩ := lt_sharp_iff.1 ht
  refine lt_dmax_iff.2 ⟨k, hk, ?_⟩
  have h2 := osc_le hF k t 0
  simp only [sub_zero] at h2
  have h3 : l < dmean k (fun s => ‖F s‖ₑ) t := by
    by_contra h
    exact absurd (h1.trans_le h2) (not_lt.2 (mul_le_mul_right (not_lt.1 h) 2))
  exact (ENNReal.rpow_lt_rpow h3 hp0).trans_le (dmean_rpow_le hp hF.meas.eNorm k t)

/-! ### The inequality of Fefferman and Stein -/

/-- The good-`λ` inequality. -/
theorem good_lambda (N : ℕ) {F : ℝ → X} (hF : Bd F) (g : ℝ≥0∞) (hg : g ≤ 1) {l : ℝ≥0∞} (hl0 : l ≠ 0)
    (hl : l ≠ ⊤) :
    circ {t | 2 * l < dmax N (fun s => ‖F s - ∫ u, F u ∂circ‖ₑ) t} ≤
      2 * circ {t | g * l < sharp N F t} +
        2 * g * circ {t | l < dmax N (fun s => ‖F s - ∫ u, F u ∂circ‖ₑ) t} := by
  set m := ∫ u, F u ∂circ with hm
  set h : ℝ → ℝ≥0∞ := fun s => ‖F s - m‖ₑ with hh
  -- the mean over the circle
  have h00 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∫⁻ s, h s ∂circ ≤ sharp N F t := by
    intro t ht
    have h1 : idx 0 t = 1 := by simpa using idx_mem (k := 0) ht
    have h2 : avg 0 F t = m := by rw [avg, h1, hm, circ, cell]; simp
    rw [← dmean_zero ht]
    refine le_trans (le_of_eq ?_) (osc_le_sharp (Nat.zero_le N) F t)
    rw [osc, h2]
  have hSm : MeasurableSet {t | g * l < sharp N F t} := measurableSet_lt measurable_const (measurable_sharp N F)
  by_cases hbig : l < ∫⁻ s, h s ∂circ
  · -- small levels
    have h1 : circ {t | g * l < sharp N F t} = 1 := by
      refine le_antisymm prob_le_one ?_
      have : circ (Set.Ioc 0 1) = 1 := by simp [circ]
      rw [← this]
      refine measure_mono fun t ht => ?_
      exact ((mul_le_of_le_one_left' hg).trans_lt hbig).trans_le (h00 t ht)
    calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ ≤ 2 * circ {t | g * l < sharp N F t} := by rw [h1]; norm_num
      _ ≤ _ := le_self_add
  · rw [not_lt] at hbig
    set B := {t | 2 * l < dmax N h t} with hB
    set G := {t | g * l < sharp N F t} with hG
    have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_dmax N h)
    have key : ∀ k ∈ range (N + 1), circ (stopSet h l k ∩ (B \ G)) ≤ 2 * g * circ (stopSet h l k) := by
      intro k hk
      have hkN : k ≤ N := by simpa [Nat.lt_succ_iff] using hk
      have hA := (isLevel_stopSet h l k).measurableSet
      have hS : MeasurableSet (stopSet h l k ∩ (B \ G)) := hA.inter (hBm.diff hSm)
      rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hA, lintegral_circ_cells k,
        lintegral_circ_cells k, mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [lintegral_indicator_one hS, lintegral_indicator_one hA, Measure.restrict_apply hS,
        Measure.restrict_apply hA]
      rcases Set.eq_empty_or_nonempty (stopSet h l k ∩ (B \ G) ∩ cell k j) with he | ⟨t, ⟨ht1, ht2, ht3⟩, ht4⟩
      · rw [he, measure_empty]; exact zero_le
      have ht01 := cell_subset_unit hj ht4
      have hcell : stopSet h l k ∩ cell k j = cell k j := Set.inter_eq_right.2 fun s hs =>
        isLevel_stopSet h l k t s ((mem_cell.1 ht4).trans (mem_cell.1 hs).symm) ht1
      rw [hcell]
      -- the level is positive
      obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        have := ht1.1
        rw [dmean_zero ht01] at this
        exact absurd this (not_lt.2 hbig)
      set a := avg i F t with ha
      set u : ℝ → ℝ≥0∞ := (cell (i + 1) j).indicator fun s => ‖F s - a‖ₑ with hu
      have hc : ‖a - m‖ₑ ≤ l := (enorm_avg_sub_le hF i t m).trans (ht1.2 i (Nat.lt_succ_self i))
      have hsub : stopSet h l (i + 1) ∩ (B \ G) ∩ cell (i + 1) j ⊆ {s | l < dmax N u s} ∩ Set.Ioc 0 1 := by
        rintro s ⟨⟨hs1, hs2, -⟩, hs4⟩
        refine ⟨?_, cell_subset_unit hj hs4⟩
        obtain ⟨n, hn, hn2⟩ := lt_dmax_iff.1 hs2
        have hin : i + 1 ≤ n := by
          by_contra hcon
          have h5 := hs1.2 n (by omega)
          exact absurd (hn2.trans_le h5) (not_lt.2 (by rw [two_mul]; exact le_self_add))
        refine lt_dmax_iff.2 ⟨n, hn, ?_⟩
        have h6 : dmean n h s ≤ dmean n u s + ‖a - m‖ₑ := by
          rw [← dmean_add_const, dmean, dmean]
          gcongr 2 ^ n * ?_
          refine setLIntegral_mono_ae' (measurableSet_cell _ _) (Filter.Eventually.of_forall fun x hx => ?_)
          have hx' : x ∈ cell (i + 1) j := by
            have := cell_subset hin s hx
            rwa [mem_cell.1 hs4] at this
          rw [hu, Set.indicator_of_mem hx']
          have : F x - m = (F x - a) + (a - m) := by abel
          simp only [hh]
          rw [this]; exact eNorm_add_le _ _
        by_contra hcon
        refine absurd (hn2.trans_le (h6.trans (add_le_add (not_lt.1 hcon) hc))) ?_
        rw [two_mul]; exact lt_irrefl _
      have h7 : l * volume (stopSet h l (i + 1) ∩ (B \ G) ∩ cell (i + 1) j) ≤ l * (2 * g * volume (cell (i + 1) j)) := by
        calc l * volume (stopSet h l (i + 1) ∩ (B \ G) ∩ cell (i + 1) j)
            ≤ l * circ {s | l < dmax N u s} := by
              refine mul_le_mul_right ?_ _
              rw [circ, Measure.restrict_apply (measurableSet_lt measurable_const (measurable_dmax N u))]
              exact measure_mono hsub
          _ ≤ ∫⁻ s, u s ∂circ := weak_dmax N u l
          _ = ∫⁻ s in cell (i + 1) j, ‖F s - a‖ₑ := by
              rw [hu, lintegral_indicator (measurableSet_cell _ _), setLIntegral_cell_circ hj]
          _ ≤ ∫⁻ s in cell i (idx i t), ‖F s - a‖ₑ := by
              refine lintegral_mono_set ?_
              rw [← mem_cell.1 ht4]
              exact cell_subset (Nat.le_succ i) t
          _ = (2 ^ i)⁻¹ * osc i F t := by
              rw [osc, dmean, ← mul_assoc, mul_comm (2 ^ i)⁻¹, two_pow_mul_inv, one_mul]
          _ ≤ (2 ^ i)⁻¹ * (g * l) := by
              gcongr
              exact (osc_le_sharp (by omega) F t).trans (not_lt.1 ht3)
          _ = l * (2 * g * volume (cell (i + 1) j)) := by
              rw [volume_cell, pow_succ, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
              have : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
              calc _ = (2 ^ i)⁻¹ * (g * l) * (2 * 2⁻¹) := by rw [this, mul_one]
                _ = _ := by ring
      exact (ENNReal.mul_le_mul_iff_right hl0 hl).1 h7
    have hBsub : B ⊆ G ∪ ⋃ k ∈ range (N + 1), (stopSet h l k ∩ (B \ G)) := by
      intro t ht
      by_cases htG : t ∈ G
      · exact Or.inl htG
      · right
        have h1 : t ∈ {t | l < dmax N h t} :=
          lt_of_le_of_lt (by rw [two_mul]; exact le_self_add) (show 2 * l < dmax N h t from ht)
        rw [lt_dmax_eq] at h1
        simp only [Set.mem_iUnion, exists_prop] at h1 ⊢
        obtain ⟨k, hk, h2⟩ := h1
        exact ⟨k, hk, h2, ht, htG⟩
    calc circ B ≤ circ G + ∑ k ∈ range (N + 1), circ (stopSet h l k ∩ (B \ G)) :=
          (measure_mono hBsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
      _ ≤ circ G + ∑ k ∈ range (N + 1), 2 * g * circ (stopSet h l k) := by gcongr with k hk; exact key k hk
      _ = circ G + 2 * g * circ {t | l < dmax N h t} := by
          rw [← mul_sum, lt_dmax_eq, measure_biUnion_finset (stopSet_disjoint h l _)
            fun k _ => (isLevel_stopSet h l k).measurableSet]
      _ ≤ _ := by
          gcongr
          rw [two_mul]; exact le_self_add

theorem dmean_ne_top {F : ℝ → X} (hF : Bd F) (k : ℕ) (t : ℝ) : dmean k (fun s => ‖F s‖ₑ) t ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hF.exists_enorm
  refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M)) ?_
  rw [← dmean_const k (M : ℝ≥0∞) t]
  exact dmean_mono hM t

theorem dmax_le_of_bound {h : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ t, h t ≤ M) (N : ℕ) (t : ℝ) : dmax N h t ≤ M := by
  refine Finset.sup_le fun k _ => ?_
  rw [← dmean_const k M t]
  exact dmean_mono hM t

/-- The constant in the inequality of Fefferman and Stein. -/
noncomputable def fsConst (r : ℝ) : ℝ≥0∞ := 2 ^ (r + 1) * (2 * ((2 ^ (-r - 2) : ℝ≥0∞)⁻¹) ^ r)

theorem sharp_ne_top {F : ℝ → X} (hF : Bd F) (N : ℕ) (t : ℝ) : sharp N F t ≠ ⊤ := by
  refine ne_of_lt ((Finset.sup_lt_iff (by simp)).2 fun k _ => (osc_le hF k t 0).trans_lt ?_)
  simp only [sub_zero]
  exact (ENNReal.mul_ne_top (by simp) (dmean_ne_top hF k t)).lt_top

theorem fsConst_ne_top {r : ℝ} (hr : 0 < r) : fsConst r ≠ ⊤ := by
  have h2 : (2 ^ (-r - 2) : ℝ≥0∞) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff]
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))
    (ENNReal.mul_ne_top (by simp) (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.inv_ne_top.2 h2)))

/-- The dyadic maximal function is controlled by the sharp function. -/
theorem lintegral_dmax_le {r : ℝ} (hr : 0 < r) (N : ℕ) {F : ℝ → X} (hF : Bd F) :
    ∫⁻ t, dmax N (fun s => ‖F s - ∫ u, F u ∂circ‖ₑ) t ^ r ∂circ ≤
      fsConst r * ∫⁻ t, sharp N F t ^ r ∂circ := by
  set h : ℝ → ℝ≥0∞ := fun s => ‖F s - ∫ u, F u ∂circ‖ₑ with hh
  set g : ℝ≥0∞ := 2 ^ (-r - 2) with hg
  have hg0 : g ≠ 0 := by simp [hg, ENNReal.rpow_eq_zero_iff]
  have hg1 : g ≤ 1 := by
    rw [hg, ← ENNReal.rpow_zero (x := 2)]
    exact ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hgt : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hg1
  obtain ⟨M, hM⟩ := (hF.sub (bd_const (∫ u, F u ∂circ))).exists_enorm
  have hG : ∀ t, dmax N h t ≤ M := dmax_le_of_bound hM N
  have hGf : ∀ t, dmax N h t ≠ ⊤ := fun t => ne_top_of_le_ne_top ENNReal.coe_ne_top (hG t)
  have hosc : ∀ k t, osc k F t ≤ 2 * M := fun k t =>
    (osc_le hF k t _).trans (mul_le_mul_right ((dmean_mono hM t).trans (dmean_const k _ t).le) 2)
  have hSf : ∀ t, sharp N F t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.coe_ne_top (r := M)))
      (Finset.sup_le fun k _ => hosc k t)
  set J := ∫⁻ t, dmax N h t ^ r ∂circ with hJ
  set S := ∫⁻ t, sharp N F t ^ r ∂circ with hS
  have hJf : J ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le (ENNReal.coe_ne_top (r := M))) ?_
    refine (lintegral_mono fun t => ENNReal.rpow_le_rpow (hG t) hr.le).trans (by simp)
  have e1 : ∫⁻ t, (dmax N h t / 2) ^ r ∂circ = (2 ^ r)⁻¹ * J := by
    rw [hJ, ← lintegral_const_mul _ ((measurable_dmax N h).pow_const r)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.div_rpow_of_nonneg _ _ hr.le, ENNReal.div_eq_inv_mul]
  have e2 : ∫⁻ t, (sharp N F t / g) ^ r ∂circ = g⁻¹ ^ r * S := by
    rw [hS, ← lintegral_const_mul _ ((measurable_sharp N F).pow_const r)]
    refine lintegral_congr fun t => ?_
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  have h1 : (2 ^ r)⁻¹ * J ≤ 2 * (g⁻¹ ^ r * S) + 2 * g * J := by
    rw [← e1, ← e2, hJ, layer hr ((measurable_dmax N h).div_const 2) fun t => ENNReal.div_ne_top (hGf t) (by simp),
      layer hr ((measurable_sharp N F).div_const g) fun t => ENNReal.div_ne_top (hSf t) hg0,
      layer hr (measurable_dmax N h) hGf]
    have hmeas : ∀ G : ℝ → ℝ≥0∞, Measurable G →
        Measurable fun σ : ℝ => ENNReal.ofReal (σ ^ (r - 1)) * circ {t | ENNReal.ofReal σ < G t} := by
      intro G _
      refine (measurable_ofReal_rpow _).mul (Antitone.measurable fun a b hab => measure_mono fun t ht => ?_)
      exact (ENNReal.ofReal_le_ofReal hab).trans_lt ht
    rw [mul_left_comm 2, mul_left_comm (2 * g), ← mul_add]
    gcongr
    rw [← lintegral_const_mul _ (hmeas _ ((measurable_sharp N F).div_const g)),
      ← lintegral_const_mul _ (hmeas _ (measurable_dmax N h)), ← lintegral_add_left
        ((hmeas _ ((measurable_sharp N F).div_const g)).const_mul _)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (Filter.Eventually.of_forall fun σ hσ => ?_)
    have hσ' : ENNReal.ofReal σ ≠ 0 := by simpa using hσ
    have h2 := good_lambda N hF g hg1 hσ' ENNReal.ofReal_ne_top
    have e3 : {t | ENNReal.ofReal σ < dmax N h t / 2} = {t | 2 * ENNReal.ofReal σ < dmax N h t} := by
      ext t; rw [Set.mem_ofPred_eq, ENNReal.lt_div_iff_mul_lt (by simp) (by simp), mul_comm]; rfl
    have e4 : {t | ENNReal.ofReal σ < sharp N F t / g} = {t | g * ENNReal.ofReal σ < sharp N F t} := by
      ext t; rw [Set.mem_ofPred_eq, ENNReal.lt_div_iff_mul_lt (Or.inl hg0) (Or.inl hgt), mul_comm]; rfl
    rw [e3, e4, mul_left_comm 2, mul_left_comm (2 * g), ← mul_add]
    gcongr
  have e5 : (2 ^ r : ℝ≥0∞)⁻¹ = 2 * g + 2 * g := by
    rw [← two_mul, ← mul_assoc, hg, show (2 : ℝ≥0∞) * 2 = 2 ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq],
      ← ENNReal.rpow_add _ _ (by simp) (by simp), ← ENNReal.rpow_neg]
    congr 1; ring
  rw [e5, add_mul] at h1
  have hfin : 2 * g * J ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hgt) hJf
  have h3 : 2 * g * J ≤ 2 * (g⁻¹ ^ r * S) := (ENNReal.add_le_add_iff_right hfin).1 h1
  have e6 : (2 : ℝ≥0∞) ^ (r + 1) * (2 * g) = 1 := by
    rw [hg, ← mul_assoc, mul_right_comm, ← ENNReal.rpow_add _ _ (by simp) (by simp)]
    rw [show r + 1 + (-r - 2) = -1 by ring, ENNReal.rpow_neg_one]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  calc J = 2 ^ (r + 1) * (2 * g * J) := by rw [← mul_assoc, e6, one_mul]
    _ ≤ 2 ^ (r + 1) * (2 * (g⁻¹ ^ r * S)) := by gcongr
    _ = fsConst r * S := by rw [fsConst, ← hg]; ring

/-- Dyadic means of a continuous function converge to the function. -/
theorem tendsto_dmean {F : ℝ → X} (hF : Continuous F) (t : ℝ) :
    Filter.Tendsto (fun k => dmean k (fun s => ‖F s‖ₑ) t) Filter.atTop (nhds ‖F t‖ₑ) := by
  have hcts : ContinuousAt (fun s => ‖F s‖ₑ) t := (continuous_eNorm.comp hF).continuousAt
  refine ENNReal.tendsto_nhds eNorm_ne_top |>.2 fun ε hε => ?_
  have h1 := (ENNReal.tendsto_nhds eNorm_ne_top).1 hcts ε hε
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have h3 : ∀ s ∈ cell k (idx k t), ‖F s‖ₑ ∈ Set.Icc (‖F t‖ₑ - ε) (‖F t‖ₑ + ε) := by
    intro s hs
    refine h2 ?_
    have h0 : (0 : ℝ) < 2 ^ k := by positivity
    have ht := mem_cell_idx k t
    rw [cell, Set.mem_Ioc, div_lt_iff₀ h0, le_div_iff₀ h0] at hs ht
    have h4 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ K := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have h5 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
    refine lt_of_lt_of_le ?_ (h4.trans hK.le)
    rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  constructor
  · rw [← dmean_const k (‖F t‖ₑ - ε) t, dmean, dmean]
    gcongr 2 ^ k * ?_
    exact setLIntegral_mono_ae' (measurableSet_cell _ _) (Filter.Eventually.of_forall fun s hs => (h3 s hs).1)
  · conv_rhs => rw [← dmean_const k (‖F t‖ₑ + ε) t]
    rw [dmean, dmean]
    gcongr 2 ^ k * ?_
    exact setLIntegral_mono_ae' (measurableSet_cell _ _) (Filter.Eventually.of_forall fun s hs => (h3 s hs).2)

/-- **The inequality of Fefferman and Stein** for continuous functions: the `L^r` norm of a function with
mean zero is controlled by that of the dyadic sharp functions. -/
theorem fefferman_stein {r : ℝ} (hr : 0 < r) {F : ℝ → X} (hF : Bd F) (hc : Continuous F) {B : ℝ≥0∞}
    (hB : ∀ N, ∫⁻ t, sharp N F t ^ r ∂circ ≤ B) :
    ∫⁻ t, ‖F t - ∫ u, F u ∂circ‖ₑ ^ r ∂circ ≤ fsConst r * B := by
  set m := ∫ u, F u ∂circ
  have hlim : ∀ t, ‖F t - m‖ₑ ^ r = Filter.liminf (fun N => dmean N (fun s => ‖F s - m‖ₑ) t ^ r) Filter.atTop :=
    fun t => (((ENNReal.continuous_rpow_const).tendsto _).comp
      (tendsto_dmean (hc.sub continuous_const) t)).liminf_eq.symm
  simp only [hlim]
  refine (lintegral_liminf_le fun N => (measurable_dmean N _).pow_const r).trans ?_
  refine Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall fun N => ?_)
  calc ∫⁻ t, dmean N (fun s => ‖F s - m‖ₑ) t ^ r ∂circ
      ≤ ∫⁻ t, dmax N (fun s => ‖F s - m‖ₑ) t ^ r ∂circ :=
        lintegral_mono fun t => ENNReal.rpow_le_rpow (dmean_le_dmax le_rfl _ t) hr.le
    _ ≤ fsConst r * ∫⁻ t, sharp N F t ^ r ∂circ := lintegral_dmax_le hr N hF
    _ ≤ fsConst r * B := by gcongr; exact hB N

end osc

end IntervalDecompositionExtrapolation
