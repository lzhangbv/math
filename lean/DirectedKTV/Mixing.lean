import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- A finite symmetric lazy kernel. We use counting measure throughout. -/
noncomputable section
namespace DirectedMix
open Finset
variable {S : Type} [Fintype S]

structure Chain (S : Type) [Fintype S] where
  P : S → S → ℝ
  symm : ∀ x y, P x y = P y x
  row : ∀ x, ∑ y, P x y = 1
  nn : ∀ x y, 0 ≤ P x y
  hold : ∀ x, 1 ≤ 2 * P x x

def norm2 (f : S → ℝ) := ∑ x, f x ^ 2
def diff (f : S → ℝ) (x y : S) := (f x - f y)^2
def energy (K : Chain S) (f : S → ℝ) := ∑ x, ∑ y, K.P x y * diff f x y
def step (K : Chain S) (f : S → ℝ) (x : S) := ∑ y, K.P x y * f y
def quad (K : Chain S) (f : S → ℝ) := ∑ x, f x * step K f x

theorem Chain.col (K : Chain S) (y : S) : ∑ x, K.P x y = 1 := by
  simp_rw [fun x => K.symm x y]
  exact K.row y

theorem step_sum (K : Chain S) (f : S → ℝ) : ∑ x, step K f x = ∑ x, f x := by
  unfold step
  rw [sum_comm]
  simp_rw [← sum_mul, K.col, one_mul]

theorem sum_diff (f : S → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, ∑ y, diff f x y = 2 * Fintype.card S * norm2 f := by
  unfold diff norm2
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf,
    mul_zero, sub_zero, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem energy_id (K : Chain S) (f : S → ℝ) :
    energy K f = 2 * norm2 f - 2 * quad K f := by
  have row : (∑ x, ∑ y, K.P x y * f x ^ 2) = norm2 f := by
    simp_rw [← sum_mul, K.row, one_mul]; rfl
  have col : (∑ x, ∑ y, K.P x y * f y ^ 2) = norm2 f := by
    rw [sum_comm]
    simp_rw [← sum_mul, K.col, one_mul]; rfl
  calc
    _ = (∑ x, ∑ y, K.P x y * f x ^ 2) + (∑ x, ∑ y, K.P x y * f y ^ 2)
      - 2 * quad K f := by
        unfold energy diff quad step
        simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ = _ := by rw [row,col];ring

theorem quad_nn (K : Chain S) (f : S → ℝ) : 0 ≤ quad K f := by
  have h (x : S) :
      2 * f x ^ 2 ≤ ∑ y, K.P x y * (f x + f y)^2 := by
    have hl := single_le_sum (s := univ)
      (f := fun y => K.P x y * (f x + f y)^2)
      (fun y _ => mul_nonneg (K.nn x y) (sq_nonneg _)) (mem_univ x)
    apply le_trans _ hl
    nlinarith [mul_le_mul_of_nonneg_right (K.hold x) (sq_nonneg (f x))]
  have hb : 2 * norm2 f ≤ 4 * norm2 f - energy K f := by
    apply le_trans (b := ∑ x, ∑ y, K.P x y * (f x + f y)^2)
    · unfold norm2; rw [mul_sum]; exact sum_le_sum fun x _ => h x
    rw [le_sub_iff_add_le]
    have hc : (∑ x, ∑ y, K.P x y * f y ^ 2) = norm2 f := by
      rw [sum_comm]
      simp_rw [← sum_mul, K.col, one_mul]; rfl
    have hr : (∑ x, ∑ y, K.P x y * f x ^ 2) = norm2 f := by
      simp_rw [← sum_mul, K.row, one_mul]; rfl
    rw [show 4 * norm2 f = 2 * (∑ x, ∑ y, K.P x y * f x ^ 2) +
        2 * (∑ x, ∑ y, K.P x y * f y ^ 2) by rw [hc, hr];ring]
    unfold energy diff
    simp only [mul_sum, ← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring)
  rw [energy_id] at hb
  linarith

theorem quad_expand (K : Chain S) (f g : S → ℝ) (a b : ℝ) :
    quad K (fun i => a*f i + b*g i) =
    a^2 * quad K f + 2*a*b * (∑ x, g x * step K f x) + b^2 * quad K g := by
  have cross : ∑ x, f x * step K g x = ∑ x, g x * step K f x := by
    unfold step
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [K.symm y x];ring
  rw [show 2*a*b * (∑ x, g x * step K f x) =
      a*b * (∑ x, f x * step K g x) + a*b * (∑ x, g x * step K f x) by rw [cross];ring]
  unfold quad step
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def PI (K : Chain S) (C : ℝ) := ∀ f : S → ℝ, (∑ x, f x = 0) →
    2 * norm2 f ≤ C * energy K f

theorem contraction (K : Chain S) {C : ℝ} (hC : 1 < C) (hp : PI K C)
    (f : S → ℝ) (hf : ∑ x, f x = 0) :
    norm2 (step K f) ≤ (1 - 1/C)^2 * norm2 f := by
  let a := 1 - 1/C
  have cp : 0 < C := by linarith
  have ap : 0 < a := by unfold a; rw [sub_pos, div_lt_iff₀ cp]; linarith
  have ub (g : S → ℝ) (hg : ∑ x, g x = 0) : quad K g ≤ a * norm2 g := by
    have h := hp g hg
    rw [energy_id] at h
    unfold a
    apply le_of_mul_le_mul_left _ cp
    field_simp
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (ub f hf) (sq_nonneg a)
  have h2 := ub (step K f) ((step_sum K f).trans hf)
  have h3 := quad_nn K (fun x => a * f x + (-1) * step K f x)
  rw [quad_expand] at h3
  have H : ∑ x, step K f x * step K f x = norm2 (step K f) := by
    simp only [norm2, sq]
  rw [H] at h3
  change norm2 (step K f) ≤ a^2 * _
  apply le_of_mul_le_mul_left _ ap
  linarith

def law [DecidableEq S] (K : Chain S) (z : S) : ℕ → S → ℝ
  | 0 => fun x => if x=z then 1 else 0
  | t+1 => step K (law K z t)

def center [DecidableEq S] (K : Chain S) (z : S) (t : ℕ) (x : S) :=
    law K z t x - 1 / (Fintype.card S : ℝ)

def tv [DecidableEq S] (K : Chain S) (z : S) (t : ℕ) : ℝ :=
    (∑ x, |center K z t x|) / 2

variable [DecidableEq S]

theorem law_sum (K : Chain S) (z : S) (t : ℕ) : ∑ x, law K z t x = 1 := by
  induction t with
  | zero => simp [law]
  | succ t ih => rw [law, step_sum, ih]

theorem center_sum (K : Chain S) (z : S) (t : ℕ) : ∑ x, center K z t x = 0 := by
  have : Nonempty S := ⟨z⟩
  have hn : (Fintype.card S : ℝ) ≠ 0 := by positivity
  simp [center, sum_sub_distrib, law_sum, hn]

theorem center_step (K : Chain S) (z : S) (t : ℕ) :
    center K z (t+1) = step K (center K z t) := by
  funext x
  simp only [center, law, step, mul_sub, sum_sub_distrib, ← sum_mul, K.row, one_mul]

theorem initial (K : Chain S) (z : S) : norm2 (center K z 0) ≤ 1 := by
  have : Nonempty S := ⟨z⟩
  let a := 1/(Fintype.card S : ℝ)
  have hn : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have h : norm2 (center K z 0) = 1 - a := by
    calc
      _ = ∑ x, ((if x = z then 1 - 2*a else 0) + a^2) := by
        apply sum_congr rfl
        intro x _
        change ((if x=z then (1:ℝ) else 0) - a)^2 = _
        split <;> ring
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
          sum_const, card_univ, nsmul_eq_mul]
        unfold a
        field_simp
        ring
  rw [h]; exact sub_le_self _ (by unfold a; positivity)

theorem norm_decay (K : Chain S) {C : ℝ} (hC : 1 < C) (hp : PI K C)
    (z : S) (t : ℕ) :
    norm2 (center K z t) ≤ Real.exp (-(t : ℝ)/C)^2 := by
  induction t with
  | zero => simpa using initial K z
  | succ t ih =>
    have cp : 0 < C := by linarith
    have ha : 0 ≤ 1 - 1/C := by rw [sub_nonneg,div_le_iff₀ cp];linarith
    have hab : 1 - 1/C ≤ Real.exp (-1/C) := by rw [show 1 - 1/C = -1/C + 1 by ring]; exact Real.add_one_le_exp _
    rw [center_step]
    apply (contraction K hC hp _ (center_sum K z t)).trans
    rw [Nat.cast_succ, show -((t:ℝ)+1)/C = -1/C + -(t:ℝ)/C by ring, Real.exp_add, mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ ha hab _) ih (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)

theorem mixing (K : Chain S) {C ε : ℝ} (hC : 1 < C) (hp : PI K C) (he : 0 < ε)
    (z : S) (t : ℕ) (ht : C * (Real.log (Fintype.card S) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    tv K z t ≤ ε := by
  have : Nonempty S := ⟨z⟩
  have hn : (0:ℝ) < Fintype.card S := by positivity
  have cp : 0 < C := by linarith
  have a := (le_div_iff₀ cp).mpr ((mul_comm _ C).trans_le ht)
  have b : Real.log (Fintype.card S) + (-(t:ℝ)/C + -(t:ℝ)/C) ≤
      Real.log ε + Real.log ε := by
    rw [one_div, Real.log_inv] at a
    rw [neg_div]
    linarith
  have b' := Real.exp_le_exp.mpr b
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hn, Real.exp_log he,
    ← sq, ← sq] at b'
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun _ => (1:ℝ))
      (fun i => |center K z t i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one] at c
  have d := c.trans ((mul_le_mul_of_nonneg_left (norm_decay K hC hp z t) hn.le).trans b')
  unfold tv
  nlinarith
end DirectedMix
