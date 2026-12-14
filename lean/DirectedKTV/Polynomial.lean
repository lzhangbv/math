import DirectedKTV.Incidence

/-!
# Uniform stationary measure and an explicit polynomial time threshold

The symmetric transition operator in Mixing acts on column vectors.
Its iterates starting at a point mass are also the forward probability laws.
-/
noncomputable section
namespace DirectedMix
open Finset
variable {S : Type} [Fintype S]

theorem uniform_normalized (S : Type) [Fintype S] [Nonempty S] :
    (∑ _x : S, 1 / (Fintype.card S : ℝ)) = 1 := by
  have hp : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp [hp]

theorem uniform_stationary (K : Chain S) (y : S) :
    (∑ x, 1 / (Fintype.card S : ℝ) * K.P x y) = 1 / (Fintype.card S : ℝ) := by
  rw [← Finset.mul_sum, K.col, mul_one]

theorem uniform_balance (K : Chain S) (x y : S) :
    1 / (Fintype.card S : ℝ) * K.P x y = 1 / (Fintype.card S : ℝ) * K.P y x := by
  rw [K.symm x y]

theorem law_forward [DecidableEq S] (K : Chain S) (z : S) (t : ℕ) (y : S) :
    law K z (t+1) y = ∑ x, law K z t x * K.P x y := by
  rw [law]
  exact Finset.sum_congr rfl fun x _ => by rw [K.symm y x, mul_comm]

theorem law_nn [DecidableEq S] (K : Chain S) (z : S) (t : ℕ) (y : S) :
    0 ≤ law K z t y := by
  induction t generalizing y with
  | zero =>
    simp only [law]
    split <;> norm_num
  | succ t ih =>
    rw [law_forward]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (K.nn x y)

end DirectedMix

namespace Q8.Polynomial
open Q8.Repair Q8.Kernel DirectedMix
variable {n : ℕ}

theorem state_card (r c : Margin n) : Fintype.card (State r c) ≤ 2^(n^2) := by
  refine (Fintype.card_subtype_le (Exact r c)).trans ?_
  simp only [Table, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, sq, pow_mul]
  exact le_rfl

theorem log_card (r c : Margin n) :
    Real.log (Fintype.card (State r c)) ≤ (n : ℝ)^2 := by
  by_cases h : Fintype.card (State r c) = 0
  · rw [h, Nat.cast_zero, Real.log_zero]
    positivity
  have hp : 0 < (Fintype.card (State r c) : ℝ) := by positivity
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ Real.log ((2:ℝ)^(n^2)) := Real.log_le_log hp (by exact_mod_cast state_card r c)
    _ = (n : ℝ)^2 * Real.log 2 := by rw [Real.log_pow, Nat.cast_pow]
    _ ≤ (n : ℝ)^2 := mul_le_of_le_one_right (sq_nonneg _) h2

/-- The logarithmic factor at accuracy 1/4 contributes at most n².
The other factor is 6 n⁸ (n²+1)¹⁷ ≤ 6 · 2¹⁷ n⁴². -/
theorem threshold (r c : Margin n) (hn : 3 ≤ n) :
    Routes.C (n^2) * (Real.log (Fintype.card (State r c)) / 2 + Real.log 4) ≤
      786432 * (n : ℝ)^44 := by
  have h9 : (9:ℝ) ≤ (n:ℝ)^2 := by
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hlog : Real.log (Fintype.card (State r c)) / 2 + Real.log 4 ≤ (n:ℝ)^2 := by
    linarith [log_card r c, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have h17 : ((n:ℝ)^2 + 1)^17 ≤ (2 * (n:ℝ)^2)^17 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 17
  unfold Routes.C
  rw [Nat.cast_pow]
  calc
    _ ≤ 6 * ((n:ℝ)^2)^4 * ((n:ℝ)^2+1)^17 * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 6 * ((n:ℝ)^2)^4 * (2 * (n:ℝ)^2)^17 * (n:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h17 (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end Q8.Polynomial
