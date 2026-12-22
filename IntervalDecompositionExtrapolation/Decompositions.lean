import IntervalDecompositionExtrapolation.CalderonZygmund

/-!
# Decompositions of the integers into intervals

The `ℓ^q (L^p)` decompositions of Deng, Lorist and Veraar over arbitrary partitions of `ℤ` into
intervals, `0 < q ≤ ∞`, their reduction to finite families of bounded intervals, and the extension of
the lower estimates from trigonometric polynomials to bounded functions.
-/

open Finset MeasureTheory
open scoped Real ENNReal NNReal

namespace IntervalDecompositionExtrapolation

/-! ### Norms of families in `[0, ∞]` -/

/-- The `ℓ^q` norm of a family in `[0, ∞]`, a supremum for `q = ∞`. -/
noncomputable def seqNorm {κ : Type*} (q : ℝ≥0∞) (u : κ → ℝ≥0∞) : ℝ≥0∞ :=
  if q = ⊤ then ⨆ k, u k else (∑' k, u k ^ q.toReal) ^ (1 / q.toReal)

section seq
variable {κ ι : Type*}

theorem seqNorm_top (u : κ → ℝ≥0∞) : seqNorm ⊤ u = ⨆ k, u k := if_pos rfl

theorem seqNorm_of_ne_top {q : ℝ≥0∞} (hq : q ≠ ⊤) (u : κ → ℝ≥0∞) :
    seqNorm q u = (∑' k, u k ^ q.toReal) ^ (1 / q.toReal) := if_neg hq

theorem seqNorm_ofReal {q : ℝ} (hq : 0 < q) (u : κ → ℝ≥0∞) :
    seqNorm (ENNReal.ofReal q) u = (∑' k, u k ^ q) ^ (1 / q) := by
  rw [seqNorm_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]

theorem seqNorm_mono {q : ℝ≥0∞} {u v : κ → ℝ≥0∞} (h : ∀ k, u k ≤ v k) : seqNorm q u ≤ seqNorm q v := by
  unfold seqNorm
  split_ifs
  · exact iSup_mono h
  · have : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    gcongr; exact h _

theorem seqNorm_comp_le {q : ℝ≥0∞} (u : κ → ℝ≥0∞) {e : ι → κ} (he : Function.Injective e) :
    seqNorm q (fun i => u (e i)) ≤ seqNorm q u := by
  unfold seqNorm
  split_ifs
  · exact iSup_comp_le u e
  · have : 0 ≤ q.toReal := ENNReal.toReal_nonneg
    gcongr
    exact ENNReal.tsum_comp_le_tsum_of_injective he fun k => u k ^ q.toReal

theorem seqNorm_comp_eq {q : ℝ≥0∞} (hq : q ≠ 0) {u : κ → ℝ≥0∞} {e : ι → κ} (he : Function.Injective e)
    (h0 : ∀ k, k ∉ Set.range e → u k = 0) : seqNorm q (fun i => u (e i)) = seqNorm q u := by
  refine le_antisymm (seqNorm_comp_le u he) ?_
  unfold seqNorm
  split_ifs with h
  · refine iSup_le fun k => ?_
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      exact le_iSup (fun i => u (e i)) i
    · rw [h0 k hk]; exact zero_le
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    refine le_of_eq ?_
    congr 1
    refine (he.tsum_eq fun k hk => ?_).symm
    by_contra hcon
    exact hk (by simp only [h0 k hcon, ENNReal.zero_rpow_of_pos hq0])

theorem seqNorm_zero {q : ℝ≥0∞} (hq : q ≠ 0) : seqNorm q (fun _ : κ => 0) = 0 := by
  unfold seqNorm
  split_ifs with h
  · simp
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    simp [ENNReal.zero_rpow_of_pos hq0, hq0]

theorem le_seqNorm {q : ℝ≥0∞} (hq : q ≠ 0) (u : κ → ℝ≥0∞) (k : κ) : u k ≤ seqNorm q u := by
  unfold seqNorm
  split_ifs with h
  · exact le_iSup u k
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    rw [one_div, ENNReal.le_rpow_inv_iff hq0]
    exact ENNReal.le_tsum (f := fun k => u k ^ q.toReal) k

theorem seqNorm_unique [Unique κ] {q : ℝ≥0∞} (hq : q ≠ 0) (u : κ → ℝ≥0∞) : seqNorm q u = u default := by
  unfold seqNorm
  split_ifs with h
  · rw [iSup_unique]
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    rw [tsum_eq_single default fun b hb => absurd (Unique.eq_default b) hb, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

theorem seqNorm_const_mul {q : ℝ≥0∞} (hq : q ≠ 0) (c : ℝ≥0∞) (u : κ → ℝ≥0∞) :
    seqNorm q (fun k => c * u k) = c * seqNorm q u := by
  unfold seqNorm
  split_ifs with h
  · exact (ENNReal.mul_iSup _ _).symm
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

theorem seqNorm_rpow {q : ℝ≥0∞} (hq : q ≠ 0) {a : ℝ} (ha : 0 < a) (u : κ → ℝ≥0∞) :
    seqNorm q (fun k => u k ^ a) = seqNorm (q * ENNReal.ofReal a) u ^ a := by
  have ha' : ENNReal.ofReal a ≠ 0 := by simpa using ha
  by_cases h : q = ⊤
  · subst h
    rw [ENNReal.top_mul ha', seqNorm_top, seqNorm_top]
    refine le_antisymm (iSup_le fun k => ENNReal.rpow_le_rpow (le_iSup u k) ha.le) ?_
    rw [← ENNReal.le_rpow_inv_iff ha]
    exact iSup_le fun k => (ENNReal.le_rpow_inv_iff ha).2 (le_iSup (fun k => u k ^ a) k)
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq h
    rw [seqNorm_of_ne_top h, seqNorm_of_ne_top (ENNReal.mul_ne_top h ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le, ← ENNReal.rpow_mul]
    simp only [← ENNReal.rpow_mul]
    congr 1
    · simp only [mul_comm]
    · field_simp

theorem seqNorm_add_le [Fintype κ] {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : κ → ℝ≥0∞) :
    seqNorm q (fun k => u k + v k) ≤ seqNorm q u + seqNorm q v := by
  by_cases h : q = ⊤
  · subst h
    simp only [seqNorm_top]
    exact iSup_le fun k => add_le_add (le_iSup u k) (le_iSup v k)
  · have hq1 : 1 ≤ q.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono h hq
    simp only [seqNorm_of_ne_top h, tsum_fintype]
    exact ENNReal.Lp_add_le univ u v hq1

/-- The `ℓ^q` norms decrease in `q`. -/
theorem seqNorm_antitone {q s : ℝ≥0∞} (hq : q ≠ 0) (hqs : q ≤ s) (u : κ → ℝ≥0∞) :
    seqNorm s u ≤ seqNorm q u := by
  by_cases hs : s = ⊤
  · subst hs
    rw [seqNorm_top]
    exact iSup_le fun k => le_seqNorm hq u k
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top hs hqs
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos hq hqt
  have hqs' : q.toReal ≤ s.toReal := ENNReal.toReal_mono hs hqs
  have hs0 : 0 < s.toReal := hq0.trans_le hqs'
  set V := seqNorm q u with hV
  have h1 : ∑' k, u k ^ q.toReal = V ^ q.toReal := by
    rw [hV, seqNorm_of_ne_top hqt, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  rw [seqNorm_of_ne_top hs, one_div, ENNReal.rpow_inv_le_iff hs0]
  calc ∑' k, u k ^ s.toReal ≤ ∑' k, V ^ (s.toReal - q.toReal) * u k ^ q.toReal := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have : s.toReal = (s.toReal - q.toReal) + q.toReal := by ring
        conv_lhs => rw [this, ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq0.le]
        gcongr
        exact le_seqNorm hq u k
    _ = V ^ s.toReal := by
        rw [ENNReal.tsum_mul_left, h1, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq0.le]
        congr 1; ring

end seq

/-! ### Definitions -/

section defs
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

variable {X} in
open Classical in
/-- The part `D_J f = ∑_{n ∈ J} f̂(n) e_n` of the trigonometric polynomial `f = trigPoly S c`. -/
noncomputable def freqPart (J : Set ℤ) (S : Finset ℤ) (c : ℤ → X) : ℝ → X :=
  trigPoly (S.filter (· ∈ J)) c

/-- Interval partitions of `ℤ`: partitions into nonempty order-connected sets.  Half-lines, `ℤ` itself
and infinite partitions are admitted. -/
def IsIntervalPartition (𝓘 : Set (Set ℤ)) : Prop :=
  Setoid.IsPartition 𝓘 ∧ ∀ J ∈ 𝓘, J.OrdConnected

/-- The lower `ℓ^q (L^p)` decomposition with constant `L` for all interval partitions of `ℤ`. -/
def LowerPartition (q : ℝ≥0∞) (p : ℝ) (L : ℝ≥0) : Prop :=
  ∀ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 → ∀ (S : Finset ℤ) (c : ℤ → X),
    seqNorm q (fun J : 𝓘 => circleNorm p (freqPart J S c)) ≤ L * circleNorm p (trigPoly S c)

/-- The upper `ℓ^q (L^p)` decomposition with constant `U` for all interval partitions of `ℤ`. -/
def UpperPartition (q : ℝ≥0∞) (p : ℝ) (U : ℝ≥0) : Prop :=
  ∀ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 → ∀ (S : Finset ℤ) (c : ℤ → X),
    circleNorm p (trigPoly S c) ≤ U * seqNorm q (fun J : 𝓘 => circleNorm p (freqPart J S c))

/-- The space has lower `ℓ^q (L^p)` decompositions. -/
def HasLower (q : ℝ≥0∞) (p : ℝ) : Prop := ∃ L : ℝ≥0, LowerPartition X q p L

/-- The space has upper `ℓ^q (L^p)` decompositions. -/
def HasUpper (q : ℝ≥0∞) (p : ℝ) : Prop := ∃ U : ℝ≥0, UpperPartition X q p U

/-- Boundedness of the Riesz projection `∑ f̂(n) e_n ↦ ∑_{n ≥ 0} f̂(n) e_n` on `L^p(X)`. -/
def RieszBounded (p : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (S : Finset ℤ) (c : ℤ → X),
    circleNorm p (trigPoly (S.filter (0 ≤ ·)) c) ≤ C * circleNorm p (trigPoly S c)

/-- The lower estimate for finite families of disjoint bounded intervals. -/
def LowerFin (q : ℝ≥0∞) (p : ℝ) (L : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    ∀ (S : Finset ℤ) (c : ℤ → X),
      seqNorm q (fun i => circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c)) ≤ L * circleNorm p (trigPoly S c)

/-- The upper estimate for finite families of disjoint bounded intervals which contain all frequencies. -/
def UpperFin (q : ℝ≥0∞) (p : ℝ) (U : ℝ≥0) : Prop :=
  ∀ (N : ℕ) (a b : Fin N → ℤ), (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) →
    ∀ (S : Finset ℤ) (c : ℤ → X), (∀ n ∈ S, ∃ i, n ∈ Ico (a i) (b i)) →
      circleNorm p (trigPoly S c) ≤ U * seqNorm q (fun i => circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c))

end defs

/-! ### Partitions and finite families -/

section reduction
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem freqPart_eq_zero {J : Set ℤ} {S : Finset ℤ} (h : ∀ n ∈ S, n ∉ J) (c : ℤ → X) :
    freqPart J S c = 0 := by
  classical
  funext t
  simp [freqPart, trigPoly, filter_eq_empty_iff.mpr h]

theorem circleNorm_zero (p : ℝ) : circleNorm p (0 : ℝ → X) = 0 := by simp [circleNorm]

theorem freqPart_Ico (a b : ℤ) (S : Finset ℤ) (c : ℤ → X) :
    freqPart (Set.Ico a b) S c = trigPoly (S ∩ Ico a b) c := by
  unfold freqPart
  congr 1
  ext n
  simp

/-- On a finite set of frequencies an interval of integers may be replaced by a bounded one which is
contained in it. -/
theorem exists_Ico_of_ordConnected {J : Set ℤ} (hJ : J.OrdConnected) (S : Finset ℤ) (c : ℤ → X) :
    ∃ a b : ℤ, (∀ n ∈ Ico a b, n ∈ J) ∧ (∀ n ∈ S, n ∈ J → n ∈ Ico a b) ∧
      freqPart J S c = trigPoly (S ∩ Ico a b) c := by
  classical
  suffices h : ∃ a b : ℤ, (∀ n ∈ Ico a b, n ∈ J) ∧ ∀ n ∈ S, n ∈ J → n ∈ Ico a b by
    obtain ⟨a, b, h1, h2⟩ := h
    refine ⟨a, b, h1, h2, ?_⟩
    have : S.filter (· ∈ J) = S ∩ Ico a b := by
      ext n
      simp only [mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1, h2 n h.1 h.2⟩, fun h => ⟨h.1, h1 n h.2⟩⟩
    rw [freqPart, this]
  rcases (S.filter (· ∈ J)).eq_empty_or_nonempty with h | h
  · exact ⟨0, 0, by simp, fun n hn hnJ => absurd hnJ (filter_eq_empty_iff.mp h hn)⟩
  · refine ⟨(S.filter (· ∈ J)).min' h, (S.filter (· ∈ J)).max' h + 1, fun n hn => ?_,
      fun n hn hnJ => ?_⟩
    · rw [mem_Ico, Int.lt_add_one_iff] at hn
      exact hJ.out (mem_filter.mp (min'_mem _ h)).2 (mem_filter.mp (max'_mem _ h)).2 hn
    · have hm : n ∈ S.filter (· ∈ J) := mem_filter.mpr ⟨hn, hnJ⟩
      rw [mem_Ico, Int.lt_add_one_iff]
      exact ⟨min'_le _ _ hm, le_max' _ _ hm⟩

/-- A disjoint family of intervals with any index type, seen through finitely many frequencies, is a
finite disjoint family of bounded intervals. -/
theorem exists_finite_family {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (c : ℤ → X) :
    ∃ (N : ℕ) (a b : Fin N → ℤ) (e : Fin N → κ), Function.Injective e ∧
      (∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) ∧
      (∀ n ∈ S, ∀ k, n ∈ J k → ∃ i, n ∈ Ico (a i) (b i)) ∧
      (∀ i, freqPart (J (e i)) S c = trigPoly (S ∩ Ico (a i) (b i)) c) ∧
      ∀ k, k ∉ Set.range e → freqPart (J k) S c = 0 := by
  classical
  choose a b h1 h2 h3 using fun k => exists_Ico_of_ordConnected (hJ k) S c
  have hfin : {k | ∃ n ∈ S, n ∈ J k}.Finite := by
    have : {k | ∃ n ∈ S, n ∈ J k} = ⋃ n ∈ (S : Set ℤ), {k | n ∈ J k} := by ext k; simp
    rw [this]
    refine S.finite_toSet.biUnion fun n _ => Set.Subsingleton.finite fun k hk l hl => ?_
    by_contra hkl
    exact Set.disjoint_left.mp (hd hkl) hk hl
  let T := hfin.toFinset
  let e := T.equivFin.symm
  refine ⟨T.card, fun i => a (e i), fun i => b (e i), fun i => e i,
    fun i j hij => e.injective (Subtype.ext hij), fun i j hij => ?_, fun n hn k hk => ?_,
    fun i => h3 _, fun k hk => freqPart_eq_zero (fun n hn hnJ => hk ?_) c⟩
  · have hne : (e i : κ) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
    exact Finset.disjoint_left.mpr fun n hi hj =>
      Set.disjoint_left.mp (hd hne) (h1 _ n hi) (h1 _ n hj)
  · have hkT : k ∈ T := hfin.mem_toFinset.mpr ⟨n, hn, hk⟩
    refine ⟨e.symm ⟨k, hkT⟩, ?_⟩
    simpa using h2 k n hn hk
  · exact ⟨e.symm ⟨k, hfin.mem_toFinset.mpr ⟨n, hn, hnJ⟩⟩, by simp⟩

variable {q : ℝ≥0∞} {p : ℝ}

/-- The lower estimate for disjoint families of intervals of integers with any index type. -/
theorem LowerFin.family {L : ℝ≥0} (h : LowerFin X q p L) (hq : q ≠ 0)
    {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (c : ℤ → X) :
    seqNorm q (fun k => circleNorm p (freqPart (J k) S c)) ≤ L * circleNorm p (trigPoly S c) := by
  obtain ⟨N, a, b, e, he, h1, -, h3, h4⟩ := exists_finite_family hJ hd S c
  rw [← seqNorm_comp_eq hq he fun k hk => by rw [h4 k hk, circleNorm_zero]]
  simp only [h3]
  exact h N a b h1 S c

/-- The upper estimate for disjoint families of intervals of integers, with any index type, whose union
contains all frequencies. -/
theorem UpperFin.family {U : ℝ≥0} (h : UpperFin X q p U) (hq : q ≠ 0)
    {κ : Type*} {J : κ → Set ℤ} (hJ : ∀ k, (J k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (J k) (J l)) (S : Finset ℤ) (hS : ∀ n ∈ S, ∃ k, n ∈ J k)
    (c : ℤ → X) :
    circleNorm p (trigPoly S c) ≤ U * seqNorm q (fun k => circleNorm p (freqPart (J k) S c)) := by
  obtain ⟨N, a, b, e, he, h1, h2, h3, h4⟩ := exists_finite_family hJ hd S c
  rw [← seqNorm_comp_eq hq he fun k hk => by rw [h4 k hk, circleNorm_zero]]
  simp only [h3]
  exact h N a b h1 S c fun n hn => (hS n hn).elim fun k hk => h2 n hn k hk

/-- Finitely many disjoint bounded intervals are completed to an interval partition of `ℤ` by the
points outside their union. -/
theorem exists_partition_of_family {N : ℕ} {a b : Fin N → ℤ}
    (hd : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) (S : Finset ℤ) (c : ℤ → X)
    (hq : q ≠ 0) :
    ∃ 𝓘 : Set (Set ℤ), IsIntervalPartition 𝓘 ∧
      seqNorm q (fun i => circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c)) ≤
        seqNorm q (fun J : 𝓘 => circleNorm p (freqPart J S c)) ∧
      ((∀ n ∈ S, ∃ i, n ∈ Ico (a i) (b i)) →
        seqNorm q (fun J : 𝓘 => circleNorm p (freqPart J S c)) ≤
          seqNorm q (fun i => circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c))) := by
  classical
  let P : Set ℤ := {n | ∀ i, n ∉ Ico (a i) (b i)}
  let A : Set (Set ℤ) := {J | ∃ i, J = Set.Ico (a i) (b i) ∧ J.Nonempty}
  let B : Set (Set ℤ) := {J | ∃ n ∈ P, J = {n}}
  have huniq : ∀ i j n, n ∈ Ico (a i) (b i) → n ∈ Ico (a j) (b j) → i = j := fun i j n hi hj => by
    by_contra hij
    exact Finset.disjoint_left.mp (hd i j hij) hi hj
  have hpart : IsIntervalPartition (A ∪ B) := by
    refine ⟨⟨?_, fun n => ?_⟩, ?_⟩
    · rintro (⟨i, -, h⟩ | ⟨n, -, h⟩)
      · exact Set.not_nonempty_empty h
      · exact (Set.singleton_nonempty n).ne_empty h.symm
    · by_cases hn : n ∈ P
      · refine ⟨{n}, ⟨Or.inr ⟨n, hn, rfl⟩, rfl⟩, ?_⟩
        rintro J ⟨⟨i, rfl, -⟩ | ⟨m, -, rfl⟩, hnJ⟩
        · exact absurd (by simpa using hnJ) (hn i)
        · rw [Set.mem_singleton_iff.mp hnJ]
      · obtain ⟨i, hi⟩ : ∃ i, n ∈ Ico (a i) (b i) := by simpa [P] using hn
        have hi' : n ∈ Set.Ico (a i) (b i) := by simpa using hi
        refine ⟨Set.Ico (a i) (b i), ⟨Or.inl ⟨i, rfl, ⟨n, hi'⟩⟩, hi'⟩, ?_⟩
        rintro J ⟨⟨j, rfl, -⟩ | ⟨m, hm, rfl⟩, hnJ⟩
        · rw [huniq j i n (by simpa using hnJ) hi]
        · rw [Set.mem_singleton_iff.mp hnJ] at hi
          exact absurd hi (hm i)
    · rintro J (⟨i, rfl, -⟩ | ⟨n, -, rfl⟩)
      · exact Set.ordConnected_Ico
      · exact Set.ordConnected_singleton
  let R := {i : Fin N // (Set.Ico (a i) (b i)).Nonempty}
  let g : R → (A ∪ B : Set (Set ℤ)) := fun i => ⟨Set.Ico (a i) (b i), Or.inl ⟨i, rfl, i.2⟩⟩
  have hg : Function.Injective g := fun i j hij => by
    obtain ⟨n, hn⟩ := i.2
    have h : Set.Ico (a i) (b i) = Set.Ico (a j) (b j) := congrArg Subtype.val hij
    exact Subtype.ext (huniq i j n (by simpa using hn) (by rw [h] at hn; simpa using hn))
  have hR : seqNorm q (fun i => circleNorm p (trigPoly (S ∩ Ico (a i) (b i)) c)) =
      seqNorm q (fun i : R => circleNorm p (freqPart (g i) S c)) := by
    rw [← seqNorm_comp_eq hq (e := fun i : R => (i : Fin N)) Subtype.val_injective]
    · simp only [g, freqPart_Ico]
    · intro i hi
      have : ¬ (Set.Ico (a i) (b i)).Nonempty := fun h => hi ⟨⟨i, h⟩, rfl⟩
      rw [← freqPart_Ico, freqPart_eq_zero (fun n _ hn => this ⟨n, hn⟩), circleNorm_zero]
  refine ⟨A ∪ B, hpart, ?_, fun hS => ?_⟩
  · rw [hR]
    exact seqNorm_comp_le (fun J : (A ∪ B : Set (Set ℤ)) => circleNorm p (freqPart J S c)) hg
  · rw [hR]
    refine (seqNorm_comp_eq hq hg ?_).ge
    rintro ⟨J, ⟨i, rfl, hi⟩ | ⟨n, hn, rfl⟩⟩ hJ
    · exact absurd ⟨⟨i, hi⟩, rfl⟩ hJ
    · rw [freqPart_eq_zero (fun m hm hmn => ?_), circleNorm_zero]
      obtain ⟨i, hi⟩ := hS m hm
      rw [Set.mem_singleton_iff.mp hmn] at hi
      exact hn i hi

/-- **Lower decompositions: partitions and finite families.** -/
theorem lowerPartition_iff_lowerFin {L : ℝ≥0} (hq : q ≠ 0) : LowerPartition X q p L ↔ LowerFin X q p L := by
  refine ⟨fun h N a b hd S c => ?_, fun h 𝓘 h𝓘 S c => ?_⟩
  · obtain ⟨𝓘, h𝓘, h1, -⟩ := exists_partition_of_family (p := p) hd S c hq
    exact h1.trans (h 𝓘 h𝓘 S c)
  · refine h.family hq (J := fun J : 𝓘 => (J : Set ℤ)) (fun J => h𝓘.2 J J.2) ?_ S c
    exact fun J J' hne => h𝓘.1.pairwiseDisjoint J.2 J'.2 fun h => hne (Subtype.ext h)

/-- **Upper decompositions: partitions and finite families.** -/
theorem upperPartition_iff_upperFin {U : ℝ≥0} (hq : q ≠ 0) : UpperPartition X q p U ↔ UpperFin X q p U := by
  refine ⟨fun h N a b hd S c hS => ?_, fun h 𝓘 h𝓘 S c => ?_⟩
  · obtain ⟨𝓘, h𝓘, -, h2⟩ := exists_partition_of_family (p := p) hd S c hq
    exact (h 𝓘 h𝓘 S c).trans (mul_le_mul_right (h2 hS) _)
  · refine h.family hq (J := fun J : 𝓘 => (J : Set ℤ)) (fun J => h𝓘.2 J J.2) ?_ S (fun n _ => ?_) c
    · exact fun J J' hne => h𝓘.1.pairwiseDisjoint J.2 J'.2 fun h => hne (Subtype.ext h)
    · obtain ⟨J, ⟨hJ, hn⟩, -⟩ := h𝓘.1.2 n
      exact ⟨⟨J, hJ⟩, hn⟩

/-! ### The Riesz projection and single intervals -/

theorem LowerFin.antitone {s : ℝ≥0∞} {L : ℝ≥0} (h : LowerFin X q p L) (hq : q ≠ 0) (hqs : q ≤ s) :
    LowerFin X s p L := fun N a b hd S c => (seqNorm_antitone hq hqs _).trans (h N a b hd S c)

/-- A lower estimate contains the uniform boundedness of the projections onto single intervals. -/
theorem LowerFin.single {L : ℝ≥0} (h : LowerFin X q p L) (hq : q ≠ 0) (a b : ℤ) (S : Finset ℤ) (c : ℤ → X) :
    circleNorm p (trigPoly (S ∩ Ico a b) c) ≤ L * circleNorm p (trigPoly S c) := by
  have := h 1 (fun _ => a) (fun _ => b) (fun i j hij => absurd (Subsingleton.elim i j) hij) S c
  rwa [seqNorm_unique hq] at this

theorem LowerFin.rieszBounded {L : ℝ≥0} (h : LowerFin X q p L) (hq : q ≠ 0) : RieszBounded X p := by
  refine ⟨L, fun S c => ?_⟩
  obtain ⟨M, hM⟩ := S.exists_le (α := ℤ)
  have : S.filter (0 ≤ ·) = S ∩ Ico 0 (M + 1) := by
    ext n
    simp only [mem_filter, mem_inter, mem_Ico]
    exact ⟨fun h => ⟨h.1, h.2, Int.lt_add_one_iff.2 (hM n h.1)⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [this]
  exact h.single hq _ _ S c

theorem circleNorm_shift (hp : 0 < p) (S : Finset ℤ) (c : ℤ → X) (a : ℤ) :
    circleNorm p (trigPoly (S.image (· - a)) fun n => c (n + a)) = circleNorm p (trigPoly S c) := by
  refine circleNorm_congr hp (bd_trigPoly _ _).meas (bd_trigPoly _ _).meas fun t => ?_
  have h1 : trigPoly S c t = expi (a * t) • trigPoly (S.image (· - a)) (fun n => c (n + a)) t := by
    rw [trigPoly, trigPoly, sum_image fun x _ y _ hxy => by simpa using hxy, smul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [smul_smul, ← expi_add, sub_add_cancel]
    congr 2; push_cast; ring
  rw [h1, norm_smul, norm_expi, one_mul]

/-- The boundedness of the Riesz projection is the lower estimate with exponent `∞`. -/
theorem RieszBounded.lowerFin (hp : 1 ≤ p) (h : RieszBounded X p) : ∃ L : ℝ≥0, LowerFin X ⊤ p L := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC⟩ := h
  have h1 : ∀ (a : ℤ) (S : Finset ℤ) (c : ℤ → X),
      circleNorm p (trigPoly (S.filter (a ≤ ·)) c) ≤ C * circleNorm p (trigPoly S c) := by
    intro a S c
    have h2 := hC (S.image (· - a)) fun n => c (n + a)
    rw [circleNorm_shift hp0] at h2
    have h3 : (S.image (· - a)).filter (0 ≤ ·) = (S.filter (a ≤ ·)).image (· - a) := by
      ext n
      simp only [mem_filter, mem_image]
      constructor
      · rintro ⟨⟨m, hm, rfl⟩, h⟩; exact ⟨m, ⟨hm, by omega⟩, rfl⟩
      · rintro ⟨m, ⟨hm, h⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, by omega⟩
    rwa [h3, circleNorm_shift hp0] at h2
  refine ⟨2 * C, fun N a b _ S c => ?_⟩
  rw [seqNorm_top]
  refine iSup_le fun i => ?_
  rcases le_or_gt (b i) (a i) with hab | hab
  · rw [Ico_eq_empty (by omega), inter_empty]
    have : trigPoly ∅ c = 0 := by funext t; simp [trigPoly]
    rw [this, circleNorm_zero]; exact zero_le
  · have h2 : trigPoly (S ∩ Ico (a i) (b i)) c = fun t =>
        trigPoly (S.filter (a i ≤ ·)) c t + (-1 : ℂ) • trigPoly (S.filter (b i ≤ ·)) c t := by
      funext t
      have h3 : S.filter (a i ≤ ·) = (S ∩ Ico (a i) (b i)).disjUnion (S.filter (b i ≤ ·))
          (Finset.disjoint_left.2 fun n h4 h5 => by
            simp only [mem_inter, mem_Ico, mem_filter] at h4 h5; omega) := by
        ext n
        simp only [mem_filter, disjUnion_eq_union, mem_union, mem_inter, mem_Ico]
        constructor
        · rintro ⟨h4, h5⟩
          by_cases h6 : n < b i
          · exact Or.inl ⟨h4, h5, h6⟩
          · exact Or.inr ⟨h4, by omega⟩
        · rintro (⟨h4, h5, -⟩ | ⟨h4, h5⟩)
          · exact ⟨h4, h5⟩
          · exact ⟨h4, by omega⟩
      rw [trigPoly, trigPoly, trigPoly, h3, sum_disjUnion]
      simp
    rw [h2]
    refine (circleNorm_add_le hp (bd_trigPoly _ _).meas ((bd_trigPoly _ _).meas.const_smul _)).trans ?_
    have e2 : ‖(-1 : ℂ)‖ₑ = 1 := by rw [← ofReal_norm]; simp
    have h5 := circleNorm_const_smul (p := p) _ (-1 : ℂ) (bd_trigPoly (S.filter (b i ≤ ·)) c).meas
    rw [e2, one_mul] at h5
    refine (add_le_add (h1 _ S c) (h5.trans (h1 _ S c))).trans (le_of_eq ?_)
    push_cast; ring

/-! ### Bounded functions -/

variable [CompleteSpace X]

/-- The lower estimate for bounded measurable functions, with three times the constant. -/
theorem LowerFin.bounded {L : ℝ≥0} (h : LowerFin X q p L) (hp : 1 < p) {N : ℕ} {a b : Fin N → ℤ}
    (hd : ∀ i j, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j))) {f : ℝ → X} (hf : Bd f) :
    seqNorm q (fun i => circleNorm p (part (Ico (a i) (b i)) f)) ≤ 3 * L * circleNorm p f := by
  set M : ℕ := ∑ i, ((a i).natAbs + (b i).natAbs) + 1 with hM
  have hsub : ∀ i, Ico (a i) (b i) ⊆ Icc (-M : ℤ) M := by
    intro i n hn
    have h1 : (a i).natAbs + (b i).natAbs ≤ ∑ i, ((a i).natAbs + (b i).natAbs) :=
      single_le_sum (f := fun i => (a i).natAbs + (b i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    simp only [mem_Ico, mem_Icc] at hn ⊢
    omega
  obtain ⟨S, c, h1, h2⟩ := exists_reproducing hp hf M (by omega)
  have h3 := h N a b hd S c
  simp only [h1 _ (hsub _)] at h3
  refine h3.trans ?_
  calc (L : ℝ≥0∞) * circleNorm p (trigPoly S c) ≤ L * (3 * circleNorm p f) := by gcongr
    _ = _ := by ring

theorem LowerFin.bounded_single {L : ℝ≥0} (h : LowerFin X q p L) (hp : 1 < p) (hq : q ≠ 0) (a b : ℤ)
    {f : ℝ → X} (hf : Bd f) : circleNorm p (part (Ico a b) f) ≤ 3 * L * circleNorm p f := by
  have := h.bounded hp (N := 1) (a := fun _ => a) (b := fun _ => b)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) hf
  rwa [seqNorm_unique hq] at this

end reduction

end IntervalDecompositionExtrapolation
