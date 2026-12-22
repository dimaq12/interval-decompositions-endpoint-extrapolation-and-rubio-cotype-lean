import IntervalDecompositionExtrapolation.LineTransference

/-!
# Infinite partitions of the line

The `ℓ^q (L^p)` decompositions over arbitrary partitions of the line into intervals of positive length,
`1 ≤ q ≤ ∞`, are equivalent, with equal constants, to those over the partitions of `ℤ`.  The upper
estimate holds more generally for all countable partitions into intervals, and it fails if arbitrary
one-point intervals are admitted.
-/

open Finset MeasureTheory Filter
open scoped Real Topology ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Definitions -/

/-- Interval partitions of the line: partitions into nonempty order-connected sets. -/
def IsLinePartition (𝓘 : Set (Set ℝ)) : Prop := Setoid.IsPartition 𝓘 ∧ ∀ J ∈ 𝓘, J.OrdConnected

/-- The lower `ℓ^q (L^p)` decomposition on the line with constant `L`, for all partitions into intervals
of positive length and all functions with a smooth compactly supported Fourier transform. -/
def LowerLine (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ≥0∞) (p : ℝ) (L : ℝ≥0) : Prop :=
  ∀ 𝓘 : Set (Set ℝ), IsLinePartition 𝓘 → (∀ J ∈ 𝓘, J.Nontrivial) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g)) ≤ L * lineNorm p (linePart Set.univ g)

/-- The upper `ℓ^q (L^p)` decomposition on the line with constant `U`, for all partitions into intervals
of positive length and all functions with a smooth compactly supported Fourier transform. -/
def UpperLine (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (q : ℝ≥0∞) (p : ℝ) (U : ℝ≥0) : Prop :=
  ∀ 𝓘 : Set (Set ℝ), IsLinePartition 𝓘 → (∀ J ∈ 𝓘, J.Nontrivial) →
    ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      lineNorm p (linePart Set.univ g) ≤ U * seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g))

/-! ### Countability -/

theorem countable_diff_interior {J : Set ℝ} (hJ : J.OrdConnected) : (J \ interior J).Countable := by
  have h1 : {x | IsLeast J x}.Countable :=
    Set.Subsingleton.countable fun x hx y hy => IsLeast.unique hx hy
  have h2 : {x | IsGreatest J x}.Countable :=
    Set.Subsingleton.countable fun x hx y hy => IsGreatest.unique hx hy
  refine (h1.union h2).mono fun x hx => ?_
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, IsLeast, IsGreatest, hx.1, true_and, not_or, mem_lowerBounds,
    mem_upperBounds, not_forall, not_le] at hcon
  obtain ⟨⟨y, hy, hyx⟩, z, hz, hxz⟩ := hcon
  exact hx.2 (mem_interior.2 ⟨Set.Ioo y z, fun u hu => hJ.out hy hz (Set.Ioo_subset_Icc_self hu), isOpen_Ioo,
    hyx, hxz⟩)

theorem ordConnected_interior {J : Set ℝ} (hJ : J.OrdConnected) : (interior J).OrdConnected :=
  (convex_iff_ordConnected.2 hJ).interior.ordConnected

/-- Partitions into intervals of positive length are countable. -/
theorem IsLinePartition.countable {𝓘 : Set (Set ℝ)} (h : IsLinePartition 𝓘) (h1 : ∀ J ∈ 𝓘, J.Nontrivial) :
    𝓘.Countable := by
  refine (h.1.pairwiseDisjoint.mono_on (g := interior) fun J _ => interior_subset).countable_of_isOpen
    (fun J _ => isOpen_interior) fun J hJ => ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := (h1 J hJ).exists_lt
  obtain ⟨z, hz⟩ := exists_between hxy
  exact ⟨z, mem_interior.2 ⟨Set.Ioo x y, fun u hu => (h.2 J hJ).out hx hy (Set.Ioo_subset_Icc_self hu),
    isOpen_Ioo, hz⟩⟩

/-! ### Reduction to bounded intervals -/

section reduction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem exists_support_nonneg {g : ℝ → X} (h2 : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R := by
  obtain ⟨R, hR⟩ := exists_support_Ico h2
  refine ⟨|R|, abs_nonneg R, fun ξ hξ => ?_⟩
  have := hR ξ hξ
  exact ⟨(neg_le_neg (le_abs_self R)).trans this.1, this.2.trans_le (le_abs_self R)⟩

theorem linePart_inter {g : ℝ → X} {R : ℝ} (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) {J : Set ℝ}
    (hJ : MeasurableSet J) : linePart J g = linePart (J ∩ Set.Ico (-R) R) g := by
  funext x
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hJ Set.inter_subset_left fun ξ hξ => ?_
  have : g ξ = 0 := by
    by_contra h
    exact hξ.2 ⟨hξ.1, hR ξ h⟩
  rw [this, smul_zero]

/-- An interval may be replaced by a bounded one with the same part. -/
theorem exists_Ico_linePart {g : ℝ → X} {R : ℝ} (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) {J : Set ℝ}
    (hJ : J.OrdConnected) : ∃ a b : ℝ, -R ≤ a ∧ b ≤ R ∧ Set.Ioo a b ⊆ J ∧
      linePart J g = linePart (Set.Ico a b) g := by
  rw [linePart_inter hR hJ.measurableSet]
  set S := J ∩ Set.Ico (-R) R with hS
  have hSo : S.OrdConnected := hJ.inter Set.ordConnected_Ico
  rcases S.eq_empty_or_nonempty with h0 | h0
  · have h1 : -|R| ≤ |R| := (neg_nonpos.2 (abs_nonneg R)).trans (abs_nonneg R)
    refine ⟨|R|, -|R|, neg_le_abs R, (abs_le.1 le_rfl).1, by simp [Set.Ioo_eq_empty_of_le h1], ?_⟩
    rw [h0, Set.Ico_eq_empty_of_le h1]
  · have hb : BddBelow S := ⟨-R, fun x hx => hx.2.1⟩
    have ha : BddAbove S := ⟨R, fun x hx => hx.2.2.le⟩
    have h1 : Set.Ioo (sInf S) (sSup S) ⊆ S := fun x hx => by
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt h0 hx.1
      obtain ⟨z, hz, hxz⟩ := exists_lt_of_lt_csSup h0 hx.2
      exact hSo.out hy hz ⟨hyx.le, hxz.le⟩
    have h2 : S ⊆ Set.Icc (sInf S) (sSup S) := fun x hx => ⟨csInf_le hb hx, le_csSup ha hx⟩
    refine ⟨sInf S, sSup S, le_csInf h0 fun x hx => hx.2.1, csSup_le h0 fun x hx => hx.2.2.le,
      h1.trans Set.inter_subset_left, ?_⟩
    have h3 : (S : Set ℝ) =ᵐ[volume] Set.Ico (sInf S) (sSup S) := by
      have h4 : (S : Set ℝ) =ᵐ[volume] Set.Icc (sInf S) (sSup S) :=
        Filter.Eventually.set_eq (by
          filter_upwards [(Ioo_ae_eq_Icc (μ := volume) (a := sInf S) (b := sSup S)).mem_iff] with x hx
          exact ⟨fun h => h2 h, fun h => h1 (hx.2 h)⟩)
      exact h4.trans Ico_ae_eq_Icc.symm
    funext x
    exact setIntegral_congr_set h3

theorem disjoint_Ico_of_Ioo {a b a' b' : ℝ} (h : Disjoint (Set.Ioo a b) (Set.Ioo a' b')) :
    Disjoint (Set.Ico a b) (Set.Ico a' b') := by
  rw [Set.Ioo_disjoint_Ioo] at h
  rwa [Set.Ico_disjoint_Ico]

theorem seqNorm_le_of_finite {κ : Type*} {q : ℝ≥0∞} {u : κ → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ s : Finset κ, seqNorm q (fun k : s => u k) ≤ B) : seqNorm q u ≤ B := by
  by_cases hq : q = ⊤
  · subst hq
    rw [seqNorm_top]
    refine iSup_le fun k => ?_
    have h1 := h {k}
    rw [seqNorm_top] at h1
    exact (le_iSup (fun i : ({k} : Finset κ) => u i) ⟨k, mem_singleton_self k⟩).trans h1
  rcases eq_or_ne q 0 with h0 | h0
  · have h1 := h ∅
    subst h0
    simp only [seqNorm_of_ne_top hq, ENNReal.toReal_zero, div_zero, ENNReal.rpow_zero] at h1 ⊢
    exact h1
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos h0 hq
  rw [seqNorm_of_ne_top hq, one_div, ENNReal.rpow_inv_le_iff hq0, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h1 := h s
  rw [seqNorm_of_ne_top hq, one_div, ENNReal.rpow_inv_le_iff hq0, tsum_fintype] at h1
  rwa [Finset.sum_coe_sort s fun k => u k ^ q.toReal] at h1

variable {q : ℝ≥0∞} {p : ℝ}

/-- The lower estimate for disjoint families of intervals with any index type. -/
theorem LowerLineFin.family {L : ℝ≥0} (h : LowerLineFin X q p L) (hq : q ≠ 0) {κ : Type*} {J : κ → Set ℝ}
    (hJ : ∀ k, (J k).OrdConnected) (hd : Pairwise fun k l => Disjoint (J k) (J l)) {g : ℝ → X}
    (hg1 : ContDiff ℝ (⊤ : ℕ∞) g) (hg2 : HasCompactSupport g) :
    seqNorm q (fun k => lineNorm p (linePart (J k) g)) ≤ L * lineNorm p (linePart Set.univ g) := by
  obtain ⟨R, hR⟩ := exists_support_Ico hg2
  choose a b _ _ h1 h2 using fun k => exists_Ico_linePart hR (hJ k)
  refine seqNorm_le_of_finite fun s => ?_
  have h3 := h s.card (fun i => a (s.equivFin.symm i)) (fun i => b (s.equivFin.symm i)) (fun i j hij => by
    refine disjoint_Ico_of_Ioo ((hd fun h => hij ?_).mono (h1 _) (h1 _))
    exact s.equivFin.symm.injective (Subtype.ext h)) g hg1 hg2
  simp only [← h2] at h3
  rwa [seqNorm_comp_eq (u := fun k : s => lineNorm p (linePart (J k) g)) hq s.equivFin.symm.injective
    fun k hk => absurd (s.equivFin.symm.surjective k) hk] at h3

end reduction

/-! ### Short intervals -/

section short
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {p : ℝ}

theorem BddLip.small {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (hp : 1 < p) (R : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, -R ≤ a → b ≤ R → b - a ≤ δ → lineNorm p (linePart (Set.Ico a b) g) ≤ ε := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC0, hC⟩ := hg.decay R
  have hB := hg.nonneg.1
  let G : ℕ → ℝ → ℝ := fun n x => min (B * (1 / (n + 1))) (C / (1 + |x|))
  have hG0 : ∀ n x, 0 ≤ G n x := fun n x => le_min (by positivity) (by positivity)
  have hGm : ∀ n, Continuous (G n) := fun n =>
    continuous_const.min (continuous_const.div (continuous_const.add continuous_abs) fun x =>
      (by have := abs_nonneg x; linarith : (0 : ℝ) < 1 + |x|).ne')
  have hGC : ∀ n x, (1 + |x|) * ‖G n x‖ ≤ C := fun n x => by
    have hx : 0 < 1 + |x| := by positivity
    rw [Real.norm_of_nonneg (hG0 n x), mul_comm, ← le_div_iff₀ hx]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ x, G n x ^ p) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C ^ p * (1 + ‖x‖) ^ (-p)) (fun n => ?_) ?_
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · exact ((hGm n).rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable
    · exact (integrable_one_add_norm (by simpa using hp)).const_mul _
    · have hx : 0 < 1 + ‖x‖ := by positivity
      rw [Real.norm_of_nonneg (by have := hG0 n x; positivity), Real.rpow_neg hx.le, ← div_eq_mul_inv,
        ← Real.div_rpow hC0 hx.le]
      exact Real.rpow_le_rpow (hG0 n x) (min_le_right _ _) hp0.le
    · have h1 : Tendsto (fun n : ℕ => B * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul B
      have h2 : Tendsto (fun n => G n x) atTop (𝓝 0) :=
        squeeze_zero (fun n => hG0 n x) (fun n => min_le_left _ _) h1
      simpa [Real.zero_rpow hp0.ne'] using h2.rpow_const (p := p) (Or.inr hp0.le)
  rw [integral_zero] at hlim
  have h3 : Tendsto (fun n => lineNorm p (G n)) atTop (𝓝 0) := by
    have h4 := ENNReal.tendsto_ofReal (hlim.rpow_const (p := 1 / p) (Or.inr (by positivity)))
    rw [Real.zero_rpow (by positivity), ENNReal.ofReal_zero] at h4
    refine h4.congr fun n => ?_
    rw [lineNorm, eLpNorm_eq_ofReal hp0 (memLp_of_decay hp (hGm n).aestronglyMeasurable (hGC n))]
    simp only [Real.norm_of_nonneg (hG0 n _)]
  obtain ⟨n, hn⟩ := (h3.eventually_lt_const hε).exists
  refine ⟨1 / (n + 1), by positivity, fun a b ha hb hab => le_trans ?_ hn.le⟩
  refine eLpNorm_mono_real (hg.continuous_linePart a b).aestronglyMeasurable fun x => le_min ?_ ?_
  · have h5 : ‖linePart (Set.Ico a b) g x‖ ≤ B * volume.real (Set.Ico a b) :=
      norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top fun ξ _ => by
        rw [norm_smul, norm_expi, one_mul]; exact hg.bound ξ
    refine h5.trans ?_
    rw [Real.volume_real_Ico]
    gcongr
    exact max_le hab (by positivity)
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact hC a b ha hb x

/-- The parts belonging to intervals of small length have small norm, uniformly in the position. -/
theorem BddLip.small_interval {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) (hp : 1 < p) {R : ℝ}
    (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y : ℝ) (W : Set ℝ), W.OrdConnected → W ⊆ Set.Ioo (y - δ) (y + δ) →
      lineNorm p (linePart W g) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := hg.small hp R hε
  refine ⟨δ / 2, by positivity, fun y W hW hWy => ?_⟩
  obtain ⟨a, b, ha, hb, hab, e⟩ := exists_Ico_linePart hR hW
  rw [e]
  refine h a b ha hb ?_
  rcases le_or_gt b a with h1 | h1
  · linarith
  · have h2 := (Set.Ioo_subset_Ioo_iff h1).1 (hab.trans hWy)
    linarith [h2.1, h2.2]

theorem aestronglyMeasurable_linePart {g : ℝ → X} {B K : ℝ} (hg : BddLip g B K) {R : ℝ}
    (hR : ∀ ξ, g ξ ≠ 0 → ξ ∈ Set.Ico (-R) R) {W : Set ℝ} (hW : W.OrdConnected) :
    AEStronglyMeasurable (linePart W g) volume := by
  obtain ⟨a, b, -, -, -, e⟩ := exists_Ico_linePart hR hW
  rw [e]
  exact (hg.continuous_linePart a b).aestronglyMeasurable

end short

/-! ### Subdivisions with distinct labels -/

/-- A subdivision of `[s, t)` into finitely many intervals labelled by the elements of `T`, such that the
closure of the interval with label `i` is contained in `V i`. -/
structure IsSubdivision {ι : Type*} (V : ι → Set ℝ) (s t : ℝ) (T : Finset ι) (a b : ι → ℝ) : Prop where
  lt : ∀ i ∈ T, a i < b i
  sub : ∀ i ∈ T, Set.Icc (a i) (b i) ⊆ V i
  disj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Set.Ico (a i) (b i)) (Set.Ico (a j) (b j))
  union : ⋃ i ∈ T, Set.Ico (a i) (b i) = Set.Ico s t

theorem IsSubdivision.insert {ι : Type*} [DecidableEq ι] {V : ι → Set ℝ} {s t u : ℝ} {T : Finset ι} {a b : ι → ℝ}
    (h : IsSubdivision V s t T a b) (hst : s ≤ t) (htu : t < u) {i : ι} (hi : i ∉ T) (hV : Set.Icc t u ⊆ V i) :
    IsSubdivision V s u (insert i T) (Function.update a i t) (Function.update b i u) := by
  have hne : ∀ j ∈ T, j ≠ i := fun j hj h1 => hi (h1 ▸ hj)
  have hsub : ∀ j ∈ T, Set.Ico (a j) (b j) ⊆ Set.Ico s t := fun j hj => by
    rw [← h.union]; exact Set.subset_biUnion_of_mem (u := fun j => Set.Ico (a j) (b j)) hj
  have hdis : ∀ j ∈ T, Disjoint (Set.Ico (a j) (b j)) (Set.Ico t u) := fun j hj =>
    (Set.Ico_disjoint_Ico_same (a := s) (b := t) (c := u)).mono_left (hsub j hj)
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj k hk hjk => ?_, ?_⟩
  · rcases mem_insert.1 hj with rfl | hj
    · simpa using htu
    · simpa [hne j hj] using h.lt j hj
  · rcases mem_insert.1 hj with rfl | hj
    · simpa using hV
    · simpa [hne j hj] using h.sub j hj
  · rcases mem_insert.1 hj with hj' | hj' <;> rcases mem_insert.1 hk with hk' | hk'
    · exact absurd (hj'.trans hk'.symm) hjk
    · subst hj'; simpa [hne k hk'] using (hdis k hk').symm
    · subst hk'; simpa [hne j hj'] using hdis j hj'
    · simpa [hne j hj', hne k hk'] using h.disj j hj' k hk' hjk
  · rw [Finset.set_biUnion_insert]
    have e : ⋃ j ∈ T, Set.Ico (Function.update a i t j) (Function.update b i u j) = Set.Ico s t := by
      rw [← h.union]
      refine Set.iUnion₂_congr fun j hj => ?_
      rw [Function.update_of_ne (hne j hj), Function.update_of_ne (hne j hj)]
    rw [e, Function.update_self, Function.update_self, Set.union_comm]
    exact Set.Ico_union_Ico_eq_Ico hst htu.le

theorem exists_subdivision {ι : Type*} {V : ι → Set ℝ} (hV : ∀ i, (V i).OrdConnected) {t : ℕ → ℝ}
    (ht : Monotone t) (htV : ∀ n, ∃ i, Set.Icc (t n) (t (n + 1)) ⊆ V i) (n : ℕ) :
    ∃ (T : Finset ι) (a b : ι → ℝ), IsSubdivision V (t 0) (t n) T a b := by
  classical
  induction n with
  | zero => exact ⟨∅, 0, 0, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨T, a, b, h⟩ := ih
      rcases (ht n.le_succ).eq_or_lt with h0 | h0
      · exact ⟨T, a, b, by rw [← h0]; exact h⟩
      obtain ⟨i, hi⟩ := htV n
      by_cases hiT : i ∈ T
      · -- the label is in use: cut off everything to the right of the interval with this label
        have hai : a i ∈ Set.Ico (a i) (b i) := ⟨le_rfl, h.lt i hiT⟩
        have hai' : a i ∈ Set.Ico (t 0) (t n) := by
          rw [← h.union]; exact Set.mem_biUnion (s := (T : Set ι)) hiT hai
        have h1 : IsSubdivision V (t 0) (a i) (T.filter fun j => b j ≤ a i) a b := by
          refine ⟨fun j hj => h.lt j (mem_filter.1 hj).1, fun j hj => h.sub j (mem_filter.1 hj).1,
            fun j hj k hk => h.disj j (mem_filter.1 hj).1 k (mem_filter.1 hk).1, ?_⟩
          ext x
          simp only [Set.mem_iUnion, mem_filter, exists_prop]
          constructor
          · rintro ⟨j, ⟨hj, hj'⟩, hx⟩
            have h2 : x ∈ Set.Ico (t 0) (t n) := by
              rw [← h.union]; exact Set.mem_biUnion (s := (T : Set ι)) hj hx
            exact ⟨h2.1, hx.2.trans_le hj'⟩
          · intro hx
            have h2 : x ∈ Set.Ico (t 0) (t n) := ⟨hx.1, hx.2.trans hai'.2⟩
            rw [← h.union] at h2
            simp only [Set.mem_iUnion, exists_prop] at h2
            obtain ⟨j, hj, hxj⟩ := h2
            refine ⟨j, ⟨hj, ?_⟩, hxj⟩
            by_contra hcon
            have hji : j ≠ i := by rintro rfl; exact absurd hxj.1 (not_le.2 hx.2)
            exact Set.disjoint_left.1 (h.disj j hj i hiT hji) ⟨hxj.1.trans hx.2.le, not_le.1 hcon⟩ hai
        refine ⟨_, _, _, h1.insert hai'.1 (hai'.2.trans h0) (i := i) ?_ ?_⟩
        · simp only [mem_filter, not_and, not_le]
          exact fun _ => h.lt i hiT
        · exact (hV i).out (h.sub i hiT ⟨le_rfl, (h.lt i hiT).le⟩) (hi ⟨h0.le, le_rfl⟩)
      · exact ⟨_, _, _, h.insert (ht (Nat.zero_le n)) h0 hiT hi⟩

/-- A cover of a bounded closed interval by open intervals has a subordinate subdivision. -/
theorem exists_subdivision_of_cover {ι : Type*} {V : ι → Set ℝ} (hV : ∀ i, (V i).OrdConnected)
    (hVo : ∀ i, IsOpen (V i)) (hVu : ∀ x, ∃ i, x ∈ V i) {c d : ℝ} (hcd : c ≤ d) :
    ∃ (T : Finset ι) (a b : ι → ℝ), IsSubdivision V c d T a b := by
  obtain ⟨t, h0, h1, ⟨m, hm⟩, h2⟩ := exists_monotone_Icc_subset_open_cover_Icc hcd
    (c := fun i => Subtype.val ⁻¹' V i) (fun i => (hVo i).preimage continuous_subtype_val)
    (fun x _ => by simpa using hVu x)
  have h3 := exists_subdivision hV (t := fun n => (t n : ℝ)) (fun _ _ h => h1 h) (fun n => by
    obtain ⟨i, hi⟩ := h2 n
    refine ⟨i, fun x hx => ?_⟩
    have hx' : x ∈ Set.Icc c d := ⟨(t n).2.1.trans hx.1, hx.2.trans (t (n + 1)).2.2⟩
    exact @hi ⟨x, hx'⟩ hx) m
  simpa only [h0, hm m le_rfl] using h3

/-! ### The upper estimate for countable partitions -/

section upper
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {q : ℝ≥0∞} {p : ℝ}

/-- **The upper estimate for countable partitions.**  The upper estimate for finite families of bounded
intervals implies the one for all countable partitions of the line into intervals, with the same
constant. -/
theorem UpperLineFin.countable (hp : 1 < p) (hq : 1 ≤ q) {U : ℝ≥0} (h : UpperLineFin X q p U)
    {𝓘 : Set (Set ℝ)} (h𝓘 : IsLinePartition 𝓘) (hc : 𝓘.Countable) {g : ℝ → X}
    (hg1 : ContDiff ℝ (⊤ : ℕ∞) g) (hg2 : HasCompactSupport g) :
    lineNorm p (linePart Set.univ g) ≤ U * seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g)) := by
  classical
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨B, K, hg⟩ := exists_bddLip hg1 hg2
  obtain ⟨R, hR0, hR⟩ := exists_support_nonneg hg2
  have huniq : ∀ J ∈ 𝓘, ∀ J' ∈ 𝓘, ∀ x, x ∈ J → x ∈ J' → J = J' := fun J hJ J' hJ' x hx hx' =>
    (h𝓘.1.2 x).unique ⟨hJ, hx⟩ ⟨hJ', hx'⟩
  -- the points which are not interior
  set F : Set ℝ := {y | ∀ J ∈ 𝓘, y ∉ interior J} with hF
  have hFc : F.Countable := by
    refine (hc.biUnion fun J hJ => countable_diff_interior (h𝓘.2 J hJ)).mono fun y hy => ?_
    obtain ⟨J, ⟨hJ, hyJ⟩, -⟩ := h𝓘.1.2 y
    exact Set.mem_biUnion hJ ⟨hyJ, hy J hJ⟩
  have : Countable F := hFc.to_subtype
  suffices key : ∀ ε : ℝ≥0, 0 < ε → lineNorm p (linePart Set.univ g) ≤
      U * (seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g)) + 3 * ε) by
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    refine (key (η / (3 * (U + 1))) (by positivity)).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    have h1 : U * (3 * (η / (3 * (U + 1)))) ≤ η := by
      have h2 : U * (3 * (η / (3 * (U + 1)))) = η * (U / (U + 1)) := by field_simp
      rw [h2]
      exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add zero_le)
    exact_mod_cast h1
  intro ε hε
  obtain ⟨ε', hε', hsum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') F
  choose δ hδ hδ' using fun y : F => hg.small_interval hp hR (ENNReal.coe_pos.2 (hε' y))
  -- the open cover
  let V : 𝓘 ⊕ F → Set ℝ := Sum.elim (fun J => interior (J : Set ℝ)) fun y => Set.Ioo (y - δ y) (y + δ y)
  obtain ⟨T, a, b, hT⟩ := exists_subdivision_of_cover (V := V) (by
      rintro (J | y)
      · exact ordConnected_interior (h𝓘.2 J J.2)
      · exact Set.ordConnected_Ioo) (by
      rintro (J | y)
      · exact isOpen_interior
      · exact isOpen_Ioo) (fun x => by
      by_cases hx : x ∈ F
      · exact ⟨Sum.inr ⟨x, hx⟩, by simp only [V, Sum.elim_inr, Set.mem_Ioo]
                                   constructor <;> linarith [hδ ⟨x, hx⟩]⟩
      · simp only [hF, Set.mem_ofPred_eq, not_forall, not_not] at hx
        obtain ⟨J, hJ, hxJ⟩ := hx
        exact ⟨Sum.inl ⟨J, hJ⟩, hxJ⟩) (by linarith : -R ≤ R)
  set P : 𝓘 ⊕ F → Set ℝ := fun i => Set.Ico (a i) (b i) with hP
  set T₁ := T.toLeft with hT₁
  set T₂ := T.toRight with hT₂
  have hm1 : ∀ J, J ∈ T₁ ↔ Sum.inl J ∈ T := fun J => Finset.mem_toLeft
  have hm2 : ∀ y, y ∈ T₂ ↔ Sum.inr y ∈ T := fun y => Finset.mem_toRight
  have hPV : ∀ i ∈ T, P i ⊆ V i := fun i hi => Set.Ico_subset_Icc_self.trans (hT.sub i hi)
  have hPJ : ∀ J ∈ T₁, P (Sum.inl J) ⊆ (J : Set ℝ) := fun J hJ =>
    (hPV _ ((hm1 J).1 hJ)).trans interior_subset
  -- the finite estimate
  have h1 : lineNorm p (linePart Set.univ g) ≤ U * seqNorm q (fun i : T => lineNorm p (linePart (P i) g)) := by
    have h2 := h T.card (fun i => a (T.equivFin.symm i)) (fun i => b (T.equivFin.symm i)) (fun i j hij => by
      refine hT.disj _ (T.equivFin.symm i).2 _ (T.equivFin.symm j).2 fun h3 => hij ?_
      exact T.equivFin.symm.injective (Subtype.ext h3)) g hg1 hg2 (fun ξ hξ => by
      have h3 := hR ξ hξ
      rw [← hT.union] at h3
      simp only [Set.mem_iUnion, exists_prop] at h3
      obtain ⟨i, hi, hξi⟩ := h3
      exact ⟨T.equivFin ⟨i, hi⟩, by simpa using hξi⟩)
    rwa [seqNorm_comp_eq (u := fun k : T => lineNorm p (linePart (P k) g)) hq0 T.equivFin.symm.injective
      fun k hk => absurd (T.equivFin.symm.surjective k) hk] at h2
  -- the errors
  set β : 𝓘 → F → ℝ≥0∞ := fun J y => lineNorm p (linePart (J ∩ P (Sum.inr y)) g) with hβ
  set u : 𝓘 ⊕ F → ℝ≥0∞ := Sum.elim (fun J => lineNorm p (linePart J g)) 0 with hu
  set E : 𝓘 ⊕ F → ℝ≥0∞ := Sum.elim (fun J => ∑ y ∈ T₂, β J y) (fun y => (ε' y : ℝ≥0∞)) with hE
  have hint : ∀ (x : ℝ) (c d : ℝ), IntegrableOn (fun ξ => expi (x * ξ) • g ξ) (Set.Ico c d) := fun x c d => by
    have : Continuous fun ξ => expi (x * ξ) • g ξ :=
      (continuous_expi.comp (continuous_const.mul continuous_id)).smul hg.continuous
    exact (this.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have h2 : ∀ i ∈ T, lineNorm p (linePart (P i) g) ≤ u i + E i := by
    rintro (J | y) hi
    · have hJ1 : J ∈ T₁ := (hm1 J).2 hi
      have hJm : MeasurableSet (J : Set ℝ) := (h𝓘.2 J J.2).measurableSet
      have e1 : (J : Set ℝ) ∩ Set.Ico (-R) R = P (Sum.inl J) ∪ ⋃ y ∈ T₂, ((J : Set ℝ) ∩ P (Sum.inr y)) := by
        rw [← hT.union]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_union, exists_prop]
        constructor
        · rintro ⟨hxJ, i, hi', hx⟩
          rcases i with J' | y
          · left
            have : J' = J := Subtype.ext (huniq J' J'.2 J J.2 x (hPJ J' ((hm1 J').2 hi') hx) hxJ)
            rw [← this]; exact hx
          · exact Or.inr ⟨y, (hm2 y).2 hi', hxJ, hx⟩
        · rintro (hx | ⟨y, hy, hxJ, hx⟩)
          · exact ⟨hPJ J hJ1 hx, _, hi, hx⟩
          · exact ⟨hxJ, _, (hm2 y).1 hy, hx⟩
      have e2 : linePart J g = fun x => linePart (P (Sum.inl J)) g x +
          (∑ y ∈ T₂, linePart ((J : Set ℝ) ∩ P (Sum.inr y)) g) x := by
        funext x
        rw [linePart_inter hR hJm, e1, Finset.sum_apply]
        simp only [linePart]
        have hI : ∀ y ∈ T₂, IntegrableOn (fun ξ => expi (x * ξ) • g ξ) ((J : Set ℝ) ∩ P (Sum.inr y)) :=
          fun y _ => (hint x _ _).mono_set Set.inter_subset_right
        rw [setIntegral_union _ (Finset.measurableSet_biUnion _ fun y _ => hJm.inter measurableSet_Ico)
          (hint x _ _) ((integrableOn_finset_iUnion).2 hI),
          integral_biUnion_finset _ (fun y _ => hJm.inter measurableSet_Ico) _ hI]
        · intro y hy z hz hyz
          exact (hT.disj _ ((hm2 y).1 hy) _ ((hm2 z).1 hz) fun h => hyz (Sum.inr_injective h)).mono
            Set.inter_subset_right Set.inter_subset_right
        · rw [Set.disjoint_iUnion₂_right]
          intro y hy
          exact (hT.disj _ hi _ ((hm2 y).1 hy) (by simp)).mono_right Set.inter_subset_right
      have e3 : linePart (P (Sum.inl J)) g = linePart J g - ∑ y ∈ T₂, linePart ((J : Set ℝ) ∩ P (Sum.inr y)) g := by
        rw [e2]; funext x; simp
      simp only [hu, hE, Sum.elim_inl]
      rw [e3]
      exact (eLpNorm_sub_le hp1).trans (add_le_add le_rfl (eLpNorm_sum_le hp1))
    · simp only [hu, hE, Sum.elim_inr, Pi.zero_apply, zero_add]
      exact hδ' y y _ Set.ordConnected_Ico (hPV _ hi)
  have h3 : ∀ J ∈ T₁, ∀ y ∈ T₂, β J y ≤ ε' y * ((if a (Sum.inr y) ∈ (J : Set ℝ) then 1 else 0) +
      if b (Sum.inr y) ∈ (J : Set ℝ) then 1 else 0) := by
    intro J hJ y hy
    have hJo := h𝓘.2 J J.2
    have h4 : β J y ≤ ε' y := hδ' y y _ (hJo.inter Set.ordConnected_Ico)
      (Set.inter_subset_right.trans (hPV _ ((hm2 y).1 hy)))
    rcases ((J : Set ℝ) ∩ P (Sum.inr y)).eq_empty_or_nonempty with h5 | ⟨w, hwJ, hw⟩
    · have : β J y = 0 := by
        simp only [hβ, h5]
        have : linePart (∅ : Set ℝ) g = 0 := by funext x; simp [linePart]
        rw [this, lineNorm_zero]
      rw [this]; exact zero_le
    · have hx : a (Sum.inl J) ∈ P (Sum.inl J) := ⟨le_rfl, hT.lt _ ((hm1 J).1 hJ)⟩
      have hxJ := hPJ J hJ hx
      have hxy : a (Sum.inl J) ∉ P (Sum.inr y) := fun h6 =>
        Set.disjoint_left.1 (hT.disj _ ((hm1 J).1 hJ) _ ((hm2 y).1 hy) (by simp)) hx h6
      rcases lt_or_ge (a (Sum.inl J)) (a (Sum.inr y)) with h6 | h6
      · rw [if_pos (hJo.out hxJ hwJ ⟨h6.le, hw.1⟩), mul_add, mul_one]
        exact h4.trans le_self_add
      · have h7 : b (Sum.inr y) ≤ a (Sum.inl J) := not_lt.1 fun h8 => hxy ⟨h6, h8⟩
        rw [if_pos (c := b (Sum.inr y) ∈ (J : Set ℝ)) (hJo.out hwJ hxJ ⟨hw.2.le, h7⟩), mul_add, mul_one]
        exact h4.trans le_add_self
  have h4 : ∀ x : ℝ, ∑ J ∈ T₁, (if x ∈ (J : Set ℝ) then (1 : ℝ≥0∞) else 0) ≤ 1 := by
    intro x
    rw [Finset.sum_boole]
    have : #(T₁.filter fun J : 𝓘 => x ∈ (J : Set ℝ)) ≤ 1 := Finset.card_le_one.2 fun J hJ J' hJ' =>
      Subtype.ext (huniq J J.2 J' J'.2 x (mem_filter.1 hJ).2 (mem_filter.1 hJ').2)
    exact_mod_cast this
  have h5 : ∑ y ∈ T₂, (ε' y : ℝ≥0∞) ≤ ε := (ENNReal.sum_le_tsum T₂).trans hsum.le
  have h6 : ∑ i ∈ T, E i ≤ 3 * ε := by
    have e1 : T = T₁.disjSum T₂ := (Finset.toLeft_disjSum_toRight).symm
    rw [e1, Finset.sum_disjSum]
    simp only [hE, Sum.elim_inl, Sum.elim_inr]
    have h7 : ∑ J ∈ T₁, ∑ y ∈ T₂, β J y ≤ 2 * ε := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ y ∈ T₂, (ε' y : ℝ≥0∞) * 2 := by
            refine Finset.sum_le_sum fun y hy => (Finset.sum_le_sum fun J hJ => h3 J hJ y hy).trans ?_
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            gcongr
            rw [← one_add_one_eq_two]
            exact add_le_add (h4 _) (h4 _)
        _ ≤ _ := by rw [← Finset.sum_mul, mul_comm]; gcongr
    calc _ ≤ 2 * (ε : ℝ≥0∞) + ε := add_le_add h7 h5
      _ = _ := by ring
  refine h1.trans (mul_le_mul_right ?_ _)
  calc seqNorm q (fun i : T => lineNorm p (linePart (P i) g))
      ≤ seqNorm q (fun i : T => u i + E i) := seqNorm_mono fun i => h2 i i.2
    _ ≤ seqNorm q (fun i : T => u i) + seqNorm q (fun i : T => E i) := seqNorm_add_le hq _ _
    _ ≤ seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g)) + 3 * ε := by
        refine add_le_add ?_ ?_
        · refine (seqNorm_comp_le u Subtype.val_injective).trans (le_of_eq ?_)
          rw [← seqNorm_comp_eq hq0 (Sum.inl_injective (α := 𝓘) (β := F))]
          · rfl
          · rintro (J | y) hk
            · exact absurd ⟨J, rfl⟩ hk
            · rfl
        · refine (seqNorm_antitone one_ne_zero hq _).trans ?_
          rw [seqNorm_of_ne_top ENNReal.one_ne_top]
          simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one, tsum_fintype]
          rw [Finset.sum_coe_sort T E]
          exact h6

end upper

/-! ### From the line to the circle -/

section back
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {q : ℝ≥0∞} {p : ℝ}

/-- The nearest integer. -/
noncomputable def nearInt (ξ : ℝ) : ℤ := ⌊ξ + 1 / 2⌋

theorem monotone_nearInt : Monotone nearInt := fun _ _ h => Int.floor_le_floor (by linarith)

theorem nearInt_eq {n : ℤ} {ξ : ℝ} (h : |ξ - n| < 1 / 4) : nearInt ξ = n := by
  rw [abs_lt] at h
  rw [nearInt, Int.floor_eq_iff]
  constructor <;> linarith [h.1, h.2]

theorem nearInt_surjective : Function.Surjective nearInt := fun n => ⟨n, nearInt_eq (by simp)⟩

/-- The partition of the line that belongs to a partition of `ℤ`. -/
theorem isLinePartition_preimage {𝓘 : Set (Set ℤ)} (h : IsIntervalPartition 𝓘) :
    IsLinePartition ((fun J => nearInt ⁻¹' J) '' 𝓘) ∧ ∀ J ∈ (fun J => nearInt ⁻¹' J) '' 𝓘, J.Nontrivial := by
  have hne : ∀ J ∈ 𝓘, J.Nonempty := fun J hJ => Set.nonempty_iff_ne_empty.2 fun h0 => h.1.1 (h0 ▸ hJ)
  refine ⟨⟨⟨?_, fun ξ => ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨J, hJ, hJ0⟩
    obtain ⟨n, hn⟩ := hne J hJ
    obtain ⟨ξ, rfl⟩ := nearInt_surjective n
    have : ξ ∈ nearInt ⁻¹' J := hn
    change nearInt ⁻¹' J = ∅ at hJ0
    rw [hJ0] at this
    exact this
  · obtain ⟨J, ⟨hJ, hn⟩, hu⟩ := h.1.2 (nearInt ξ)
    refine ⟨nearInt ⁻¹' J, ⟨⟨J, hJ, rfl⟩, hn⟩, ?_⟩
    rintro _ ⟨⟨J', hJ', rfl⟩, hξ⟩
    rw [hu J' ⟨hJ', hξ⟩]
  · rintro _ ⟨J, hJ, rfl⟩
    exact (h.2 J hJ).preimage_mono monotone_nearInt
  · rintro _ ⟨J, hJ, rfl⟩
    obtain ⟨n, hn⟩ := hne J hJ
    refine ⟨n, ?_, n + 1 / 8, ?_, by norm_num⟩
    · rw [Set.mem_preimage, nearInt_eq (n := n) (by simp)]; exact hn
    · rw [Set.mem_preimage, nearInt_eq (n := n) (by rw [add_sub_cancel_left, abs_of_pos] <;> norm_num)]
      exact hn

variable [CompleteSpace X]

theorem tendsto_freqPart (hp : 1 < p) (S : Finset ℤ) (c : ℤ → X) (J : Set ℤ) :
    Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ)⁻¹) ^ (1 / p) *
      lineNorm p (linePart (nearInt ⁻¹' J) (bumpSum S c N))) atTop
      (𝓝 (ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) * circleNorm p (freqPart J S c))) := by
  classical
  have h1 := tendsto_lineNorm_bumpSum hp S c (J := nearInt ⁻¹' J) (S.filter (· ∈ J))
    (fun n _ hI ξ hξ => by rw [Set.mem_preimage, nearInt_eq hξ]; exact (mem_filter.1 hI).2)
    (fun n hn hI ξ hξ hJ => by
      rw [Set.mem_preimage, nearInt_eq hξ] at hJ; exact hI (mem_filter.2 ⟨hn, hJ⟩))
  have e : trigPoly (S ∩ S.filter (· ∈ J)) c = freqPart J S c := by
    rw [inter_eq_right.2 (filter_subset _ _), freqPart]
  rwa [e] at h1

theorem tendsto_whole (hp : 1 < p) (S : Finset ℤ) (c : ℤ → X) :
    Tendsto (fun N : ℕ => ENNReal.ofReal ((N : ℝ)⁻¹) ^ (1 / p) *
      lineNorm p (linePart Set.univ (bumpSum S c N))) atTop
      (𝓝 (ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) * circleNorm p (trigPoly S c))) := by
  have h1 := tendsto_lineNorm_bumpSum hp S c (J := Set.univ) S (fun _ _ _ _ _ => Set.mem_univ _)
    fun _ hn hI => absurd hn hI
  rwa [inter_self] at h1

theorem linePart_bumpSum_eq_zero {J : Set ℤ} {S : Finset ℤ} (h : ∀ n ∈ S, n ∉ J) (c : ℤ → X) {N : ℕ}
    (hN : 1 ≤ N) : linePart (nearInt ⁻¹' J) (bumpSum S c N) = 0 := by
  funext x
  rw [linePart_bumpSum S c hN ∅ (fun n _ hI => absurd hI (notMem_empty n))
    (fun n hn _ ξ hξ hJ => h n hn (by rwa [Set.mem_preimage, nearInt_eq hξ] at hJ))]
  simp [trigPoly]

/-- The members of a partition which contain one of finitely many frequencies. -/
theorem finite_relevant {𝓘 : Set (Set ℤ)} (h : IsIntervalPartition 𝓘) (S : Finset ℤ) :
    Finite {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} := by
  have h1 : {J : 𝓘 | ∃ n ∈ S, n ∈ (J : Set ℤ)} = ⋃ n ∈ (S : Set ℤ), {J : 𝓘 | n ∈ (J : Set ℤ)} := by
    ext J; simp
  have h2 : {J : 𝓘 | ∃ n ∈ S, n ∈ (J : Set ℤ)}.Finite := by
    rw [h1]
    refine S.finite_toSet.biUnion fun n _ => Set.Subsingleton.finite fun J hJ J' hJ' => ?_
    exact Subtype.ext ((h.1.2 n).unique ⟨J.2, hJ⟩ ⟨J'.2, hJ'⟩)
  exact h2.to_subtype

theorem window_const (hp : 1 < p) : ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) ≠ 0 ∧
    ENNReal.ofReal (∫ y, ‖window y‖ ^ p) ^ (1 / p) ≠ ⊤ := by
  have h1 := integral_window_rpow_pos hp
  have h2 : 0 < 1 / p := by positivity
  refine ⟨?_, ENNReal.rpow_ne_top_of_nonneg h2.le ENNReal.ofReal_ne_top⟩
  exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 h1) ENNReal.ofReal_ne_top).ne'

/-- The lower estimate on the line implies the one on the circle, with the same constant. -/
theorem LowerLine.circle (hp : 1 < p) (hq : q ≠ 0) {L : ℝ≥0} (h : LowerLine X q p L) :
    LowerPartition X q p L := by
  intro 𝓘 h𝓘 S c
  have := finite_relevant h𝓘 S
  have := Fintype.ofFinite {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)}
  obtain ⟨h0, ht⟩ := window_const hp
  obtain ⟨h1, h2⟩ := isLinePartition_preimage h𝓘
  let e : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} → ((fun J => nearInt ⁻¹' J) '' 𝓘 : Set (Set ℝ)) :=
    fun J => ⟨nearInt ⁻¹' (J : 𝓘), J, J.1.2, rfl⟩
  have he : Function.Injective e := fun J J' hJ => Subtype.ext (Subtype.ext
    (nearInt_surjective.preimage_injective (congrArg Subtype.val hJ)))
  rw [← seqNorm_comp_eq hq (e := fun J : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} => (J : 𝓘)) Subtype.val_injective
    fun J hJ => by
      rw [freqPart_eq_zero (fun n hn hnJ => hJ ⟨⟨J, n, hn, hnJ⟩, rfl⟩), circleNorm_zero]]
  have h3 := le_of_tendsto_of_tendsto (tendsto_seqNorm hq fun J : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} =>
    tendsto_freqPart hp S c (J : 𝓘)) (ENNReal.Tendsto.const_mul (tendsto_whole hp S c)
      (Or.inr (ENNReal.coe_ne_top (r := L)))) (eventually_atTop.2 ⟨1, fun N hN => by
    simp only
    rw [seqNorm_const_mul hq, mul_left_comm]
    gcongr
    exact (seqNorm_comp_le (fun J : ((fun J => nearInt ⁻¹' J) '' 𝓘 : Set (Set ℝ)) =>
      lineNorm p (linePart J (bumpSum S c N))) he).trans
        (h _ h1 h2 _ (contDiff_bumpSum S c N) (hasCompactSupport_bumpSum S c hN))⟩)
  rw [seqNorm_const_mul hq, mul_left_comm] at h3
  exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h3

/-- The upper estimate on the line implies the one on the circle, with the same constant. -/
theorem UpperLine.circle (hp : 1 < p) (hq : q ≠ 0) {U : ℝ≥0} (h : UpperLine X q p U) :
    UpperPartition X q p U := by
  intro 𝓘 h𝓘 S c
  have := finite_relevant h𝓘 S
  have := Fintype.ofFinite {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)}
  obtain ⟨h0, ht⟩ := window_const hp
  obtain ⟨h1, h2⟩ := isLinePartition_preimage h𝓘
  let e : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} → ((fun J => nearInt ⁻¹' J) '' 𝓘 : Set (Set ℝ)) :=
    fun J => ⟨nearInt ⁻¹' (J : 𝓘), J, J.1.2, rfl⟩
  have he : Function.Injective e := fun J J' hJ => Subtype.ext (Subtype.ext
    (nearInt_surjective.preimage_injective (congrArg Subtype.val hJ)))
  rw [← seqNorm_comp_eq hq (e := fun J : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} => (J : 𝓘)) Subtype.val_injective
    fun J hJ => by
      rw [freqPart_eq_zero (fun n hn hnJ => hJ ⟨⟨J, n, hn, hnJ⟩, rfl⟩), circleNorm_zero]]
  have h3 := le_of_tendsto_of_tendsto (tendsto_whole hp S c) (ENNReal.Tendsto.const_mul
    (tendsto_seqNorm hq fun J : {J : 𝓘 // ∃ n ∈ S, n ∈ (J : Set ℤ)} => tendsto_freqPart hp S c (J : 𝓘))
      (Or.inr (ENNReal.coe_ne_top (r := U)))) (eventually_atTop.2 ⟨1, fun N hN => by
    simp only
    rw [seqNorm_const_mul hq, mul_left_comm]
    gcongr
    refine (h _ h1 h2 _ (contDiff_bumpSum S c N) (hasCompactSupport_bumpSum S c hN)).trans ?_
    gcongr
    refine (seqNorm_comp_eq hq he ?_).ge
    rintro ⟨_, J, hJ, rfl⟩ hJ'
    simp only
    rw [linePart_bumpSum_eq_zero (fun n hn hnJ => hJ' ⟨⟨⟨J, hJ⟩, n, hn, hnJ⟩, rfl⟩) c hN, lineNorm_zero]⟩)
  rw [seqNorm_const_mul hq, mul_left_comm] at h3
  exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h3

/-! ### The equivalence of the line and the circle -/

/-- **Lower decompositions on the line and on the circle.**  For `1 < p < ∞` and `0 < q ≤ ∞` the lower
estimates over all partitions of the line into intervals of positive length and over all partitions of `ℤ`
into intervals hold with the same constants. -/
theorem lowerLine_iff_lowerPartition (hp : 1 < p) (hq : q ≠ 0) (L : ℝ≥0) :
    LowerLine X q p L ↔ LowerPartition X q p L := by
  refine ⟨fun h => h.circle hp hq, fun h 𝓘 h𝓘 _ g hg1 hg2 => ?_⟩
  refine (((lowerPartition_iff_lowerFin hq).1 h).line hp hq).family hq (J := fun J : 𝓘 => (J : Set ℝ))
    (fun J => h𝓘.2 J J.2) ?_ hg1 hg2
  exact fun J J' hne => h𝓘.1.pairwiseDisjoint J.2 J'.2 fun h => hne (Subtype.ext h)

/-- **Upper decompositions on the line and on the circle.**  For `1 < p < ∞` and `1 ≤ q ≤ ∞` the upper
estimates over all partitions of the line into intervals of positive length and over all partitions of `ℤ`
into intervals hold with the same constants. -/
theorem upperLine_iff_upperPartition (hp : 1 < p) (hq : 1 ≤ q) (U : ℝ≥0) :
    UpperLine X q p U ↔ UpperPartition X q p U := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  refine ⟨fun h => h.circle hp hq0, fun h 𝓘 h𝓘 h1 g hg1 hg2 => ?_⟩
  exact (((upperPartition_iff_upperFin hq0).1 h).line hp hq0).countable hp hq h𝓘 (h𝓘.countable h1) hg1 hg2

/-- **One-point intervals.**  No nonzero space satisfies an upper estimate for all partitions of the line into
intervals, if one-point intervals are admitted without restriction: for the partition into points all parts
vanish. -/
theorem not_upper_all_partitions [Nontrivial X] (hp : 1 < p) (hq : q ≠ 0) (U : ℝ≥0) :
    ¬ ∀ 𝓘 : Set (Set ℝ), IsLinePartition 𝓘 → ∀ g : ℝ → X, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g →
      lineNorm p (linePart Set.univ g) ≤ U * seqNorm q (fun J : 𝓘 => lineNorm p (linePart J g)) := by
  intro h
  have hp0 : 0 < p := by linarith
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have h1 : IsLinePartition (Set.range fun y : ℝ => ({y} : Set ℝ)) := by
    refine ⟨⟨?_, fun y => ⟨{y}, ⟨⟨y, rfl⟩, rfl⟩, ?_⟩⟩, ?_⟩
    · rintro ⟨y, hy⟩; exact Set.singleton_ne_empty y hy
    · rintro _ ⟨⟨z, rfl⟩, hz⟩; rw [Set.mem_singleton_iff.1 hz]
    · rintro _ ⟨y, rfl⟩; exact Set.ordConnected_singleton
  have h2 := h _ h1 (bumpSum {0} (fun _ => x) 1) (contDiff_bumpSum _ _ _) (hasCompactSupport_bumpSum _ _ le_rfl)
  have h3 : ∀ J : (Set.range fun y : ℝ => ({y} : Set ℝ)),
      lineNorm p (linePart J (bumpSum {0} (fun _ => x) 1)) = 0 := by
    rintro ⟨_, y, rfl⟩
    have : linePart {y} (bumpSum {0} (fun _ => x) 1) = 0 := by
      funext t; simp [linePart]
    rw [this, lineNorm_zero]
  simp only [h3, seqNorm_zero hq, mul_zero, nonpos_iff_eq_zero] at h2
  have e : linePart Set.univ (bumpSum {0} (fun _ => x) 1) = fun t => window t • x := by
    funext t
    rw [linePart_bumpSum {0} (fun _ => x) le_rfl {0} (fun _ _ _ _ _ => Set.mem_univ _)
      fun _ hn hI => absurd hn hI]
    simp [trigPoly, expi_zero]
  have hcont : Continuous fun t => window t • x := continuous_window.smul continuous_const
  rw [e, lineNorm, eLpNorm_eq_zero_iff (by simpa using hp0)] at h2
  have h4 := (Continuous.ae_eq_iff_eq volume hcont continuous_const).1 h2
  have h5 := congrFun h4 0
  exact smul_ne_zero window_zero_ne hx h5

end back

end IntervalDecompositionExtrapolation
