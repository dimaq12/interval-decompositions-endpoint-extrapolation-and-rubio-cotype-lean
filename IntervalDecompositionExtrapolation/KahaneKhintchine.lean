import IntervalDecompositionExtrapolation.Signs

/-!
# The inequalities of Lévy, Kahane and Khintchine in normed spaces

All estimates are proved for sign sums with coefficients in an arbitrary real normed space.
-/

open Finset

namespace IntervalDecompositionExtrapolation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The average of `F` over the signed sums of a list of vectors. -/
noncomputable def listAvg : List X → (X → ℝ) → ℝ
  | [], F => F 0
  | x :: l, F => (listAvg l (fun y => F (x + y)) + listAvg l (fun y => F (-x + y))) / 2

/-- The indicator of the event that the norm exceeds `t`. -/
noncomputable def ind (t : ℝ) (y : X) : ℝ := if t < ‖y‖ then 1 else 0

theorem ind_nonneg (t : ℝ) (y : X) : 0 ≤ ind t y := by unfold ind; split_ifs <;> norm_num
theorem ind_le_one (t : ℝ) (y : X) : ind t y ≤ 1 := by unfold ind; split_ifs <;> norm_num
theorem ind_neg (t : ℝ) (y : X) : ind t (-y) = ind t y := by simp [ind]

theorem listAvg_mono_of_norm_le : ∀ (l : List X) {F G : X → ℝ},
    (∀ y, ‖y‖ ≤ (l.map norm).sum → F y ≤ G y) → listAvg l F ≤ listAvg l G
  | [], F, G, h => h 0 (by simp)
  | x :: l, F, G, h => by
      have h1 := listAvg_mono_of_norm_le l (F := fun y => F (x + y)) (G := fun y => G (x + y))
        fun y hy => h _ (by simpa using (norm_add_le x y).trans (by linarith))
      have h2 := listAvg_mono_of_norm_le l (F := fun y => F (-x + y)) (G := fun y => G (-x + y))
        fun y hy => h _ (by simpa using (norm_add_le (-x) y).trans (by rw [norm_neg]; linarith))
      simp only [listAvg]
      linarith

theorem listAvg_mono (l : List X) {F G : X → ℝ} (h : ∀ y, F y ≤ G y) : listAvg l F ≤ listAvg l G :=
  listAvg_mono_of_norm_le l fun y _ => h y

theorem listAvg_const : ∀ (l : List X) (c : ℝ), listAvg l (fun _ => c) = c
  | [], _ => rfl
  | _ :: l, c => by simp [listAvg, listAvg_const l]

theorem listAvg_add : ∀ (l : List X) (F G : X → ℝ),
    listAvg l (fun y => F y + G y) = listAvg l F + listAvg l G
  | [], _, _ => rfl
  | x :: l, F, G => by
      simp only [listAvg, listAvg_add l]
      ring

theorem listAvg_mul_left : ∀ (l : List X) (c : ℝ) (F : X → ℝ),
    listAvg l (fun y => c * F y) = c * listAvg l F
  | [], _, _ => rfl
  | x :: l, c, F => by
      simp only [listAvg, listAvg_mul_left l]
      ring

theorem listAvg_sum {ι : Type*} (l : List X) (s : Finset ι) (F : ι → X → ℝ) :
    listAvg l (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, listAvg l (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using listAvg_const l 0
  | insert i s hi ih => simp only [sum_insert hi, listAvg_add, ih]

theorem listAvg_nonneg (l : List X) {F : X → ℝ} (h : ∀ y, 0 ≤ F y) : 0 ≤ listAvg l F := by
  simpa [listAvg_const] using listAvg_mono l (F := fun _ => 0) h

/-- Symmetry of the signed sums. -/
theorem listAvg_neg : ∀ (l : List X) (F : X → ℝ), listAvg l (fun y => F (-y)) = listAvg l F
  | [], F => by simp [listAvg]
  | x :: l, F => by
      have h1 := listAvg_neg l (fun y => F (-x + y))
      have h2 := listAvg_neg l (fun y => F (x + y))
      simp only [listAvg, neg_add, neg_neg]
      rw [h1, h2]
      ring

theorem listAvg_append : ∀ (l₁ l₂ : List X) (F : X → ℝ),
    listAvg (l₁ ++ l₂) F = listAvg l₁ (fun a => listAvg l₂ fun b => F (a + b))
  | [], l₂, F => by simp [listAvg]
  | x :: l, l₂, F => by
      simp only [List.cons_append, listAvg, listAvg_append l l₂, add_assoc]

/-- The probability that the norm of the signed sum exceeds `t`. -/
noncomputable def tail (l : List X) (t : ℝ) : ℝ := listAvg l (ind t)

theorem tail_nonneg (l : List X) (t : ℝ) : 0 ≤ tail l t := listAvg_nonneg l (ind_nonneg t)

theorem ind_le_add (t : ℝ) (a b : X) : ind t b ≤ ind t (a + b) + ind t (-a + b) := by
  by_cases h : t < ‖b‖
  · by_cases h1 : t < ‖a + b‖
    · have := ind_nonneg t (-a + b)
      simp only [ind, h, h1, ite_true] at this ⊢
      linarith
    · have h2 : t < ‖-a + b‖ := by
        by_contra h2
        have h3 : (2 : ℝ) • b = (a + b) + (-a + b) := by rw [two_smul]; abel
        have h4 : 2 * ‖b‖ ≤ ‖a + b‖ + ‖-a + b‖ := by
          rw [← Real.norm_two, ← norm_smul, h3]
          exact norm_add_le _ _
        linarith
      simp [ind, h, h1, h2]
  · have h1 := ind_nonneg t (a + b)
    have h2 := ind_nonneg t (-a + b)
    simp only [ind, h, ite_false] at h1 h2 ⊢
    linarith

/-- The tail of a final block of the sum is at most twice the tail of the whole sum. -/
theorem tail_suffix_le (l₁ l₂ : List X) (t : ℝ) : tail l₂ t ≤ 2 * tail (l₁ ++ l₂) t := by
  have h1 : tail l₂ t ≤ listAvg l₁ (fun a => listAvg l₂ fun b => ind t (a + b)) +
      listAvg l₁ (fun a => listAvg l₂ fun b => ind t (-a + b)) := by
    rw [← listAvg_add, ← listAvg_const l₁ (tail l₂ t)]
    refine listAvg_mono _ fun a => ?_
    rw [← listAvg_add]
    exact listAvg_mono _ fun b => ind_le_add t a b
  have h2 := listAvg_neg l₁ (fun a => listAvg l₂ fun b => ind t (a + b))
  rw [h2] at h1
  have h3 : tail (l₁ ++ l₂) t = listAvg l₁ (fun a => listAvg l₂ fun b => ind t (a + b)) :=
    listAvg_append l₁ l₂ (ind t)
  rw [h3]
  linarith

/-- The probability that some partial sum `a ± x₁ ± ⋯ ± x_k`, `k ≥ 1`, has norm larger than `t`. -/
noncomputable def hit (t : ℝ) : List X → X → ℝ
  | [], _ => 0
  | x :: l, a => ((if t < ‖a + x‖ then 1 else hit t l (a + x)) +
      (if t < ‖a - x‖ then 1 else hit t l (a - x))) / 2

theorem hit_nonneg (t : ℝ) : ∀ (l : List X) (a : X), 0 ≤ hit t l a
  | [], _ => le_rfl
  | x :: l, a => by
      have h1 := hit_nonneg t l (a + x)
      have h2 := hit_nonneg t l (a - x)
      simp only [hit]
      split_ifs <;> linarith

theorem one_le_two_mul_listAvg (l : List X) {t : ℝ} {c : X} (h : t < ‖c‖) :
    1 ≤ 2 * listAvg l (fun y => ind t (c + y)) := by
  have h1 : ∀ y, ind t c ≤ ind t (c + y) + ind t (c + -y) := fun y => by
    have := ind_le_add t y c
    rwa [add_comm y c, add_comm (-y) c] at this
  have h2 := listAvg_mono l h1
  rw [listAvg_const, listAvg_add, listAvg_neg l (fun y => ind t (c + y))] at h2
  simp only [ind, h, ite_true] at h2 ⊢
  linarith

/-- Lévy's inequality for sign sums started at an arbitrary point. -/
theorem hit_le (t : ℝ) : ∀ (l : List X) (a : X), hit t l a ≤ 2 * listAvg l (fun y => ind t (a + y))
  | [], a => by simpa [hit, listAvg] using ind_nonneg t a
  | x :: l, a => by
      have h1 : (if t < ‖a + x‖ then 1 else hit t l (a + x)) ≤
          2 * listAvg l (fun y => ind t (a + (x + y))) := by
        simp only [← add_assoc]
        split_ifs with h
        · exact one_le_two_mul_listAvg l h
        · exact hit_le t l _
      have h2 : (if t < ‖a - x‖ then 1 else hit t l (a - x)) ≤
          2 * listAvg l (fun y => ind t (a + (-x + y))) := by
        simp only [← add_assoc, ← sub_eq_add_neg]
        split_ifs with h
        · exact one_le_two_mul_listAvg l h
        · exact hit_le t l _
      simp only [hit, listAvg]
      linarith

/-- The stopping argument of Kahane: if all final blocks have tail at most `M` at `s`, then the
sum started in the ball of radius `t` leaves the ball of radius `t + s` with probability at most `M`
times the probability of leaving the ball of radius `t`. -/
theorem listAvg_le_hit_mul {t s M : ℝ} (hs : 0 ≤ s) : ∀ (l : List X) (a : X), ‖a‖ ≤ t →
    (∀ l' : List X, l' <:+ l → tail l' s ≤ M) →
    listAvg l (fun y => ind (t + s) (a + y)) ≤ hit t l a * M
  | [], a, ha, _ => by
      have : ¬ (t + s < ‖a‖) := by linarith
      simp [listAvg, hit, ind, this]
  | x :: l, a, ha, hM => by
      have h0 : tail (x :: l) s ≤ M := hM _ List.suffix_rfl
      have hM' : ∀ l' : List X, l' <:+ l → tail l' s ≤ M := fun l' h =>
        hM l' (h.trans (List.suffix_cons x l))
      have e1 : tail (x :: l) s = listAvg l (fun y => ind s (x + y)) := by
        have h := listAvg_neg l (fun y => ind s (x + y))
        have h' : (fun y => ind s (x + -y)) = fun y => ind s (-x + y) := by
          funext y
          rw [← ind_neg]
          congr 1
          abel
        rw [h'] at h
        rw [tail, listAvg, h]
        ring
      have e2 : tail (x :: l) s = listAvg l (fun y => ind s (-x + y)) := by
        have : tail (x :: l) s =
          (listAvg l (fun y => ind s (x + y)) + listAvg l (fun y => ind s (-x + y))) / 2 := rfl
        linarith
      have key : ∀ y : X, ind (t + s) (a + y) ≤ ind s y := fun y => by
        by_cases h : t + s < ‖a + y‖
        · have : s < ‖y‖ := by linarith [norm_add_le a y]
          simp [ind, h, this]
        · simpa [ind, h] using ind_nonneg s y
      have h1 : listAvg l (fun y => ind (t + s) (a + (x + y))) ≤
          (if t < ‖a + x‖ then 1 else hit t l (a + x)) * M := by
        split_ifs with h
        · rw [one_mul]
          exact (listAvg_mono l fun y => key _).trans (e1 ▸ h0)
        · simp only [← add_assoc]
          exact listAvg_le_hit_mul hs l _ (not_lt.mp h) hM'
      have h2 : listAvg l (fun y => ind (t + s) (a + (-x + y))) ≤
          (if t < ‖a - x‖ then 1 else hit t l (a - x)) * M := by
        split_ifs with h
        · rw [one_mul]
          exact (listAvg_mono l fun y => key _).trans (e2 ▸ h0)
        · simp only [← add_assoc, ← sub_eq_add_neg]
          exact listAvg_le_hit_mul hs l _ (not_lt.mp h) hM'
      simp only [listAvg, hit]
      linarith

/-- Kahane's inequality `P(‖S‖ > t + s) ≤ 4 P(‖S‖ > t) P(‖S‖ > s)` for lists. -/
theorem tail_add_le (l : List X) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    tail l (t + s) ≤ 4 * tail l t * tail l s := by
  have h1 := listAvg_le_hit_mul (t := t) (M := 2 * tail l s) hs l (0 : X) (by simpa using ht)
    (by rintro l' ⟨l₁, rfl⟩; exact tail_suffix_le l₁ l' s)
  have h2 := hit_le t l (0 : X)
  simp only [zero_add] at h1 h2
  have h3 := tail_nonneg l s
  calc tail l (t + s) ≤ hit t l 0 * (2 * tail l s) := h1
    _ ≤ (2 * tail l t) * (2 * tail l s) := by gcongr; exact h2
    _ = _ := by ring

/-- Averages over the cube of signs as averages over lists. -/
theorem signAvg_eq_listAvg : ∀ {n : ℕ} (x : Fin n → X) (F : X → ℝ),
    signAvg (fun s => F (∑ j, sgn (s j) • x j)) = listAvg (List.ofFn x) F
  | 0, x, F => by simp [signAvg, listAvg]
  | n + 1, x, F => by
      rw [signAvg_succ, List.ofFn_succ]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sgn_true, sgn_false, one_smul,
        neg_smul, listAvg]
      rw [← signAvg_eq_listAvg (fun i => x i.succ) (fun y => F (x 0 + y)),
        ← signAvg_eq_listAvg (fun i => x i.succ) (fun y => F (-x 0 + y))]

/-- The probability that some partial sum exceeds `t`, computed on the cube. -/
theorem signAvg_max_eq_hit (t : ℝ) : ∀ {n : ℕ} (x : Fin n → X) (a : X), ‖a‖ ≤ t →
    signAvg (fun s => if ∃ k, k ≤ n ∧ t < ‖a + ∑ j with j.val < k, sgn (s j) • x j‖ then 1 else 0)
      = hit t (List.ofFn x) a
  | 0, x, a, ha => by
      have : ¬ (t < ‖a‖) := not_lt.mpr ha
      simp [signAvg, hit, this]
  | n + 1, x, a, ha => by
      have split : ∀ (b : Bool) (s : Fin n → Bool),
          (∃ k, k ≤ n + 1 ∧ t < ‖a + ∑ j : Fin (n + 1) with j.val < k,
            sgn ((Fin.cons b s : Fin (n + 1) → Bool) j) • x j‖) ↔
          (∃ k, k ≤ n ∧ t < ‖(a + sgn b • x 0) + ∑ j : Fin n with j.val < k, sgn (s j) • x j.succ‖) := by
        intro b s
        have h : ∀ k, a + ∑ j : Fin (n + 1) with j.val < k + 1,
            sgn ((Fin.cons b s : Fin (n + 1) → Bool) j) • x j =
            (a + sgn b • x 0) + ∑ j : Fin n with j.val < k, sgn (s j) • x j.succ := by
          intro k
          rw [sum_filter, sum_filter, Fin.sum_univ_succ]
          simp [add_assoc]
        constructor
        · rintro ⟨k, hk, hlt⟩
          rcases k with _ | k
          · simp at hlt
            linarith
          · exact ⟨k, by omega, by rwa [h] at hlt⟩
        · rintro ⟨k, hk, hlt⟩
          exact ⟨k + 1, by omega, by rwa [h]⟩
      have main : ∀ b : Bool, signAvg (fun s : Fin n → Bool =>
          if ∃ k, k ≤ n ∧ t < ‖(a + sgn b • x 0) + ∑ j : Fin n with j.val < k, sgn (s j) • x j.succ‖
            then (1 : ℝ) else 0) =
          if t < ‖a + sgn b • x 0‖ then 1 else hit t (List.ofFn fun i : Fin n => x i.succ) (a + sgn b • x 0) := by
        intro b
        split_ifs with h
        · have : ∀ s : Fin n → Bool, ∃ k, k ≤ n ∧
              t < ‖(a + sgn b • x 0) + ∑ j : Fin n with j.val < k, sgn (s j) • x j.succ‖ :=
            fun s => ⟨0, Nat.zero_le _, by simpa using h⟩
          simp only [this, ite_true, signAvg_const]
        · exact signAvg_max_eq_hit t (fun i : Fin n => x i.succ) _ (not_lt.mp h)
      rw [signAvg_succ, List.ofFn_succ]
      simp only [split, main]
      simp only [hit, sgn_true, sgn_false, one_smul, neg_smul, ← sub_eq_add_neg]

/-- **Lévy's inequality** for sign sums in a normed space. -/
theorem levy_inequality {n : ℕ} (x : Fin n → X) {t : ℝ} (ht : 0 ≤ t) :
    signAvg (fun s => if ∃ k, k ≤ n ∧ t < ‖∑ j with j.val < k, sgn (s j) • x j‖ then 1 else 0) ≤
      2 * signAvg (fun s => if t < ‖∑ j, sgn (s j) • x j‖ then 1 else 0) := by
  have h1 := signAvg_max_eq_hit t x (0 : X) (by simpa using ht)
  have h2 := signAvg_eq_listAvg x (ind t)
  have h3 := hit_le t (List.ofFn x) (0 : X)
  simp only [zero_add] at h1 h3
  rw [h1]
  refine h3.trans (le_of_eq ?_)
  rw [← h2]
  rfl

/-- **Kahane's tail inequality** for sign sums in a normed space. -/
theorem kahane_tail_inequality {n : ℕ} (x : Fin n → X) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    signAvg (fun e => if t + s < ‖∑ j, sgn (e j) • x j‖ then 1 else 0) ≤
      4 * signAvg (fun e => if t < ‖∑ j, sgn (e j) • x j‖ then 1 else 0) *
        signAvg (fun e => if s < ‖∑ j, sgn (e j) • x j‖ then 1 else 0) := by
  have h := fun u => signAvg_eq_listAvg x (ind u)
  have h1 := tail_add_le (List.ofFn x) ht hs
  simp only [tail, ← h] at h1
  exact h1

theorem tail_multiple_le (l : List X) {t : ℝ} (ht : 0 ≤ t) (h : tail l t ≤ 1 / 8) (m : ℕ) :
    4 * tail l ((m + 1 : ℕ) * t) ≤ (1 / 2) ^ (m + 1) := by
  induction m with
  | zero => simp only [zero_add, Nat.cast_one, one_mul, pow_one]; linarith
  | succ m ih =>
      have h1 := tail_add_le l (t := (m + 1 : ℕ) * t) (s := t) (by positivity) ht
      have h2 : ((m + 1 + 1 : ℕ) : ℝ) * t = (m + 1 : ℕ) * t + t := by push_cast; ring
      rw [h2]
      have h3 := tail_nonneg l ((m + 1 : ℕ) * t)
      have h4 := tail_nonneg l t
      calc 4 * tail l ((m + 1 : ℕ) * t + t)
          ≤ (4 * tail l ((m + 1 : ℕ) * t)) * (4 * tail l t) := by linarith
        _ ≤ (1 / 2) ^ (m + 1) * (1 / 2) := by gcongr; linarith
        _ = _ := by ring

/-- An elementary bound for powers by exponentials. -/
theorem rpow_le_exp_bound {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    x ^ p ≤ (3 * p) ^ p * Real.exp (x / 3 - 1) := by
  have hp0 : 0 < p := by linarith
  have h1 : x ≤ 3 * p * Real.exp (x / (3 * p) - 1) := by
    have := Real.add_one_le_exp (x / (3 * p) - 1)
    rw [sub_add_cancel, div_le_iff₀ (by positivity)] at this
    linarith
  calc x ^ p ≤ (3 * p * Real.exp (x / (3 * p) - 1)) ^ p := by gcongr
    _ = (3 * p) ^ p * Real.exp ((x / (3 * p) - 1) * p) := by
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    _ ≤ _ := by
        gcongr
        have : (x / (3 * p) - 1) * p = x / 3 - p := by field_simp
        linarith

theorem exp_third_le : Real.exp (1 / 3) ≤ 7 / 5 := by
  have h : Real.exp (1 / 3) ^ 3 ≤ (7 / 5) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- Moment bound obtained by iterating the tail inequality. -/
theorem listAvg_rpow_le (l : List X) {t p : ℝ} (ht : 0 < t) (hp : 1 ≤ p) (h : tail l t ≤ 1 / 8) :
    listAvg l (fun y => ‖y‖ ^ p) ≤ (3 * p * t) ^ p := by
  have hp0 : 0 < p := by linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((l.map norm).sum / t)
  have hN' : (l.map norm).sum ≤ N * t := by rwa [div_le_iff₀ ht] at hN
  -- pointwise layer bound
  have h1 : ∀ y : X, ‖y‖ ≤ (l.map norm).sum →
      ‖y‖ ^ p ≤ t ^ p * (1 + ∑ m ∈ range N, ((m : ℝ) + 2) ^ p * ind ((m + 1 : ℕ) * t) y) := by
    intro y hy
    have hnn : ∀ m ∈ range N, 0 ≤ ((m : ℝ) + 2) ^ p * ind ((m + 1 : ℕ) * t) y := fun m _ =>
      mul_nonneg (by positivity) (ind_nonneg _ _)
    by_cases hyt : ‖y‖ ≤ t
    · calc ‖y‖ ^ p ≤ t ^ p * 1 := by rw [mul_one]; gcongr
        _ ≤ _ := by
          gcongr
          linarith [sum_nonneg hnn]
    · push Not at hyt
      set k := ⌈‖y‖ / t⌉₊ with hk
      have hk1 : ‖y‖ ≤ k * t := by
        have := Nat.le_ceil (‖y‖ / t); rwa [div_le_iff₀ ht] at this
      have hk2 : ((k : ℝ) - 1) * t < ‖y‖ := by
        have := Nat.ceil_lt_add_one (a := ‖y‖ / t) (by positivity)
        rw [← lt_div_iff₀ ht]
        linarith
      have hk3 : 2 ≤ k := by
        by_contra hc
        have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        nlinarith
      have hkN : k ≤ N := by
        rw [hk]
        exact Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (hy.trans hN'))
      clear_value k
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hmem : m ∈ range N := mem_range.mpr (by omega)
      have hind : ind ((m + 1 : ℕ) * t) y = 1 := by
        have : ((m + 1 : ℕ) : ℝ) * t < ‖y‖ := by
          push_cast at hk2 ⊢
          linarith
        simp only [ind, this, ite_true]
      calc ‖y‖ ^ p ≤ (((m : ℝ) + 2) * t) ^ p := by
            gcongr; push_cast at hk1; exact hk1
        _ = t ^ p * (((m : ℝ) + 2) ^ p * ind ((m + 1 : ℕ) * t) y) := by
            rw [Real.mul_rpow (by positivity) ht.le, hind]; ring
        _ ≤ _ := by
            gcongr
            linarith [single_le_sum hnn hmem]
  have h2 := listAvg_mono_of_norm_le l h1
  rw [listAvg_mul_left, listAvg_add, listAvg_const, listAvg_sum] at h2
  simp only [listAvg_mul_left] at h2
  -- summation of the geometric series
  set e := Real.exp (1 / 3) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 7 / 5 := exp_third_le
  have h3 : ∀ m ∈ range N, ((m : ℝ) + 2) ^ p * listAvg l (ind ((m + 1 : ℕ) * t)) ≤
      (3 * p) ^ p * (1 / 8 * (7 / 10) ^ m) := by
    intro m _
    have h4 := tail_multiple_le l ht.le h m
    have h5 : listAvg l (ind ((m + 1 : ℕ) * t)) ≤ (1 / 2) ^ (m + 1) / 4 := by
      have : tail l ((m + 1 : ℕ) * t) = listAvg l (ind ((m + 1 : ℕ) * t)) := rfl
      linarith
    have h6 : Real.exp (((m : ℝ) + 2) / 3 - 1) ≤ (7 / 5) ^ m := by
      have h7 : ((m : ℝ) + 2) / 3 - 1 ≤ m * (1 / 3) := by linarith
      calc Real.exp (((m : ℝ) + 2) / 3 - 1) ≤ Real.exp (m * (1 / 3)) := Real.exp_le_exp.mpr h7
        _ = e ^ m := by rw [Real.exp_nat_mul]
        _ ≤ _ := by gcongr
    calc ((m : ℝ) + 2) ^ p * listAvg l (ind ((m + 1 : ℕ) * t))
        ≤ ((3 * p) ^ p * (7 / 5) ^ m) * ((1 / 2) ^ (m + 1) / 4) := by
          gcongr
          · exact listAvg_nonneg l (ind_nonneg _)
          · exact (rpow_le_exp_bound hp (by positivity)).trans (by gcongr)
      _ = _ := by
          rw [show (7 / 10 : ℝ) = 7 / 5 * (1 / 2) by norm_num, mul_pow]
          ring
  have h8 : ∑ m ∈ range N, (1 / 8 * (7 / 10 : ℝ) ^ m) ≤ 5 / 12 := by
    rw [← mul_sum, geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (7 / 10) ^ N := by positivity
    rw [show ((7 / 10 : ℝ) ^ N - 1) / (7 / 10 - 1) = (1 - (7 / 10) ^ N) * (10 / 3) by ring]
    linarith
  have h9 : (3 : ℝ) ≤ (3 * p) ^ p := by
    calc (3 : ℝ) ≤ 3 * p := by linarith
      _ = (3 * p) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hp
  have h10 : 1 + ∑ m ∈ range N, ((m : ℝ) + 2) ^ p * listAvg l (ind ((m + 1 : ℕ) * t)) ≤ (3 * p) ^ p := by
    have := sum_le_sum h3
    rw [← mul_sum] at this
    have h11 : (3 * p) ^ p * ∑ m ∈ range N, (1 / 8 * (7 / 10 : ℝ) ^ m) ≤ (3 * p) ^ p * (5 / 12) := by
      gcongr
    linarith
  calc listAvg l (fun y => ‖y‖ ^ p) ≤ t ^ p * (3 * p) ^ p := h2.trans (by gcongr)
    _ = _ := by rw [Real.mul_rpow (by positivity) ht.le]; ring

/-- The `p`-th moment norm of a signed sum. -/
noncomputable def radNorm {n : ℕ} (p : ℝ) (x : Fin n → X) : ℝ :=
  signAvg (fun s => ‖∑ j, sgn (s j) • x j‖ ^ p) ^ (1 / p)

/-- **The Kahane–Khintchine inequality** in an arbitrary normed space, with an explicit constant. -/
theorem kahane_khintchine {n : ℕ} (x : Fin n → X) {p q : ℝ} (hq : 0 < q) (hp : 1 ≤ p) :
    radNorm p x ≤ 8 ^ (1 / q) * (3 * p) * radNorm q x := by
  have hp0 : 0 < p := by linarith
  set l := List.ofFn x
  have eA : ∀ r : ℝ, signAvg (fun s => ‖∑ j, sgn (s j) • x j‖ ^ r) = listAvg l (fun y => ‖y‖ ^ r) :=
    fun r => signAvg_eq_listAvg x (fun y => ‖y‖ ^ r)
  set σ := radNorm q x with hσ
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg (signAvg_nonneg fun _ => by positivity) _
  have hσq : listAvg l (fun y => ‖y‖ ^ q) = σ ^ q := by
    rw [hσ, radNorm, eA, ← Real.rpow_mul (listAvg_nonneg l fun _ => by positivity), one_div,
      inv_mul_cancel₀ hq.ne', Real.rpow_one]
  set K : ℝ := 8 ^ (1 / q) * (3 * p) with hK
  have hKpos : 0 < K := by positivity
  have step : ∀ τ : ℝ, σ < τ → radNorm p x ≤ K * τ := by
    intro τ hτ
    have hτ0 : 0 < τ := hσ0.trans_lt hτ
    have ht : 0 < 8 ^ (1 / q) * τ := by positivity
    have h8 : ((8 : ℝ) ^ (1 / q) * τ) ^ q = 8 * τ ^ q := by
      rw [Real.mul_rpow (by positivity) hτ0.le, ← Real.rpow_mul (by norm_num), one_div,
        inv_mul_cancel₀ hq.ne', Real.rpow_one]
    have markov : (8 * τ ^ q) * tail l (8 ^ (1 / q) * τ) ≤ σ ^ q := by
      rw [tail, ← listAvg_mul_left, ← hσq]
      refine listAvg_mono l fun y => ?_
      by_cases h : 8 ^ (1 / q) * τ < ‖y‖
      · simp only [ind, h, ite_true, mul_one, ← h8]
        gcongr
      · simp only [ind, h, ite_false, mul_zero]
        positivity
    have h18 : tail l (8 ^ (1 / q) * τ) ≤ 1 / 8 := by
      have h1 : σ ^ q ≤ τ ^ q := by gcongr
      have h2 : 0 < τ ^ q := by positivity
      by_contra hc
      push Not at hc
      nlinarith
    have h := listAvg_rpow_le l ht hp h18
    rw [radNorm, eA]
    calc listAvg l (fun y => ‖y‖ ^ p) ^ (1 / p) ≤ ((3 * p * (8 ^ (1 / q) * τ)) ^ p) ^ (1 / p) := by
          gcongr
          exact listAvg_nonneg l fun _ => by positivity
      _ = K * τ := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one, hK]
          ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := step (σ + ε / K) (by linarith [div_pos hε hKpos])
  rwa [mul_add, mul_div_cancel₀ _ hKpos.ne'] at this

/-- The first moment controls all moments, with a constant that grows linearly in the exponent. -/
theorem radNorm_le_first {n : ℕ} (x : Fin n → X) {p : ℝ} (hp : 1 ≤ p) :
    radNorm p x ≤ 24 * p * radNorm 1 x := by
  refine (kahane_khintchine x (q := 1) one_pos hp).trans (le_of_eq ?_)
  rw [one_div_one, Real.rpow_one]
  ring

/-- Comparison with the second moment, from above. -/
theorem radNorm_le_second {n : ℕ} (x : Fin n → X) {p : ℝ} (hp : 1 ≤ p) :
    radNorm p x ≤ 8 ^ (1 / (2 : ℝ)) * (3 * p) * radNorm 2 x :=
  kahane_khintchine x two_pos hp

/-- Comparison with the second moment, from below. -/
theorem radNorm_second_le {n : ℕ} (x : Fin n → X) {p : ℝ} (hp : 0 < p) :
    radNorm 2 x ≤ 8 ^ (1 / p) * (3 * 2) * radNorm p x :=
  kahane_khintchine x hp one_le_two

end IntervalDecompositionExtrapolation
