import Mathlib

/-!
# Uniform signs

Averages over the finite cube of signs `ι → Bool` with the uniform probability.
-/

open Finset

namespace IntervalDecompositionExtrapolation

/-- The sign `1` or `-1` attached to a truth value. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := by simp [sgn]
@[simp] theorem sgn_false : sgn false = -1 := by simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp

theorem sgn_beq (a b : Bool) : sgn (a == b) = sgn a * sgn b := by cases a <;> cases b <;> simp

/-- The average of a real function over the uniform cube of signs. -/
noncomputable def signAvg {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → Bool) → ℝ) : ℝ :=
  (∑ s, F s) / 2 ^ Fintype.card ι

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem signAvg_mono {F G : (ι → Bool) → ℝ} (h : ∀ s, F s ≤ G s) : signAvg F ≤ signAvg G := by
  unfold signAvg
  gcongr
  exact h _

theorem signAvg_nonneg {F : (ι → Bool) → ℝ} (h : ∀ s, 0 ≤ F s) : 0 ≤ signAvg F :=
  div_nonneg (sum_nonneg fun s _ => h s) (by positivity)

theorem signAvg_const (c : ℝ) : signAvg (fun _ : ι → Bool => c) = c := by
  simp [signAvg]

theorem signAvg_add (F G : (ι → Bool) → ℝ) :
    signAvg (fun s => F s + G s) = signAvg F + signAvg G := by
  simp [signAvg, sum_add_distrib, add_div]

theorem signAvg_mul_left (c : ℝ) (F : (ι → Bool) → ℝ) :
    signAvg (fun s => c * F s) = c * signAvg F := by
  simp [signAvg, ← mul_sum, mul_div_assoc]

theorem signAvg_equiv (e : (ι → Bool) ≃ (κ → Bool)) (F : (κ → Bool) → ℝ) :
    signAvg (fun s => F (e s)) = signAvg F := by
  have hc : (2 : ℝ) ^ Fintype.card ι = 2 ^ Fintype.card κ := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fun, Fintype.card_bool] at this
    exact_mod_cast this
  unfold signAvg
  rw [hc, e.sum_comp]

/-- Multiplication of all signs by a fixed vector of signs. -/
def twist (c : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun s i := s i == c i
  invFun s i := s i == c i
  left_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl
  right_inv s := by
    ext i
    change ((s i == c i) == c i) = s i
    cases s i <;> cases c i <;> rfl

theorem signAvg_twist (c : ι → Bool) (F : (ι → Bool) → ℝ) :
    signAvg (fun s => F (fun i => s i == c i)) = signAvg F :=
  signAvg_equiv (twist c) F

theorem signAvg_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    signAvg F = (signAvg (fun s => F (Fin.cons true s)) + signAvg fun s => F (Fin.cons false s)) / 2 := by
  unfold signAvg
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fintype.sum_bool, Fintype.card_fin, pow_succ]
  field_simp

end

end IntervalDecompositionExtrapolation
