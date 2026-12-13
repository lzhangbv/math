import Bourgain.FiniteEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Restoring arbitrary weights on the positive cells of the label partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law

variable {Ω I L X Y : Type} [Fintype Ω] (P : Law Ω)

def entropy := ∑ x, P.p x * (-Real.log (P.p x))
def avgLog (f : Ω → ℝ) := ∑ x, P.p x * Real.log (f x)

/-- Relative entropy against a possibly deficient comparison distribution. -/
theorem log_comparison (b : Ω → ℝ) (hb : ∀ x, 0 < b x) (hs : ∑ x, b x ≤ 1) :
    P.avgLog b ≤ -P.entropy := by
  have h : ∑ x, P.p x * Real.log (b x) + ∑ x, P.p x * (-Real.log (P.p x)) ≤
      (∑ x, b x) - ∑ x, P.p x := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hb x) (P.pos x)))
      (P.pos x).le
    rw [Real.log_div (hb x).ne' (P.pos x).ne', mul_sub, mul_sub, mul_div_cancel₀ _ (P.pos x).ne'] at hl
    linarith
  rw [P.total] at h
  unfold avgLog entropy
  linarith

def labelMass (t : Ω → L) (l : L) := ∑ x ∈ univ.filter (fun x => t x = l), P.p x
def labelEntropy (t : Ω → L) := ∑ x, P.p x * (-Real.log (P.labelMass t (t x)))

theorem label_pos (t : Ω → L) (x : Ω) : 0 < P.labelMass t (t x) :=
  sum_pos (fun y _ => P.pos y) ⟨x, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem row_log_le [Fintype L] (t : Ω → L) (ν : L → ℝ) (hn : ∀ l, 0 ≤ ν l)
    (hv : ∀ x, 0 < ν (t x)) (hs : ∑ l, ν l ≤ 1) :
    P.avgLog (fun x => ν (t x)) ≤ -P.labelEntropy t := by
  let b (x : Ω) := P.p x * ν (t x) / P.labelMass t (t x)
  have hb : ∀ x, 0 < b x := fun x => div_pos (mul_pos (P.pos x) (hv x)) (P.label_pos t x)
  have hm : ∑ x, b x ≤ 1 := by
    refine le_trans ?_ hs
    rw [← sum_fiberwise_of_maps_to (f := b) (g := t) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_le_sum fun l _ => ?_
    by_cases h : ∃ y, t y = l
    · obtain ⟨y,rfl⟩ := h
      have he : ∑ x ∈ univ.filter (fun x => t x = t y), b x =
          ∑ x ∈ univ.filter (fun x => t x = t y), P.p x * ν (t y) / P.labelMass t (t y) :=
        sum_congr rfl fun x hx => by unfold b; rw [(mem_filter.mp hx).2]
      rw [he, ← sum_div, ← Finset.sum_mul]
      change P.labelMass t (t y) * _ / _ ≤ _
      rw [mul_div_cancel_left₀ _ (P.label_pos t y).ne']
    · simp [not_exists.mp h, hn]
  have h := P.log_comparison b hb hm
  have he : P.avgLog b = -P.entropy + P.avgLog (fun x => ν (t x)) + P.labelEntropy t := by
    unfold avgLog entropy labelEntropy b
    rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Real.log_div (mul_pos (P.pos x) (hv x)).ne' (P.label_pos t x).ne',
      Real.log_mul (P.pos x).ne' (hv x).ne']
    ring
  linarith

variable (d : Ω → X → Y)

theorem H_full [Fintype X] (hd : Function.Injective d) : P.H d univ = P.entropy := by
  have he (x : Ω) : atom d univ x = {x} := by
    ext y
    simp only [mem_atom, mem_univ, forall_true_left, mem_singleton]
    exact ⟨fun h => hd (funext h), fun h => by rw [h]; simp⟩
  simp [H, entropy, mass, he]

/-- The dual estimate on every fiber of the forgotten label suffices, with
no independence hypothesis. The normalization is (A/D)^(2/θ). -/
theorem conditional_log_le (s : Finset X) (A : Ω → ℝ) (hA : ∀ x, 0 < A x)
    {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ)
    (hf : ∀ y, ∑ x ∈ atom d s y, (A x / D) ^ (2/θ) ≤ 1) :
    P.avgLog A ≤ Real.log D - θ/2 * (P.entropy - P.H d s) := by
  let b (x : Ω) := P.mass d s x * (A x / D) ^ (2/θ)
  have hb : ∀ x, 0 < b x := fun x =>
    mul_pos (P.mass_pos d s x) (Real.rpow_pos_of_pos (div_pos (hA x) hD) _)
  have hs : ∑ x, b x ≤ 1 := by
    calc
      _ = ∑ x, ∑ y, if x ∈ atom d s y then P.p y * (A x / D) ^ (2/θ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter, ← Finset.sum_mul]
        have he : univ.filter (fun y => x ∈ atom d s y) = atom d s x := by
          ext y
          simp only [mem_filter, mem_univ, true_and, mem_atom, eq_comm]
        rw [he]; rfl
      _ ≤ _ := by
        rw [sum_comm, ← P.total]
        refine sum_le_sum fun y _ => ?_
        rw [← sum_filter, show univ.filter (fun x => x ∈ atom d s y) = atom d s y by ext; simp,
          ← Finset.mul_sum]
        exact mul_le_of_le_one_right (P.pos y).le (hf y)
  have he : P.avgLog b = -P.H d s + (2/θ) * (P.avgLog A - Real.log D) := by
    have hc : Real.log D = ∑ x, P.p x * Real.log D := by rw [← Finset.sum_mul, P.total, one_mul]
    unfold avgLog H
    rw [hc, ← sum_neg_distrib, ← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold b
    rw [Real.log_mul (P.mass_pos d s x).ne' (Real.rpow_pos_of_pos (div_pos (hA x) hD) _).ne',
        Real.log_rpow (div_pos (hA x) hD), Real.log_div (hA x).ne' hD.ne']
    ring
  have hh := P.log_comparison b hb hs
  rw [he] at hh
  have hk := mul_le_mul_of_nonneg_left hh hθ.le
  rw [mul_add, ← mul_assoc θ (2/θ), mul_div_cancel₀ _ hθ.ne'] at hk
  linarith


variable [Fintype I] [Fintype L] (t : I → Ω → L) (ν : I → L → ℝ)

omit [Fintype L] in
theorem gibbs {Z : ℝ} (hZ : 0 < Z) (A : Ω → ℝ) (hA : ∀ x, 0 < A x)
    (hv : ∀ i x, 0 < ν i (t i x))
    (hz : ∀ x, Z * P.p x = A x * ∏ i, Real.sqrt (ν i (t i x))) :
    Real.log Z = P.entropy + P.avgLog A +
      (∑ i, P.avgLog (fun x => ν i (t i x))) / 2 := by
  have he (x : Ω) : Real.log Z = -Real.log (P.p x) + Real.log (A x) +
      (∑ i, Real.log (ν i (t i x))) / 2 := by
    have hp (i : I) (_ : i ∈ univ) := (Real.sqrt_pos.mpr (hv i x)).ne'
    have hh := congrArg Real.log (hz x)
    rw [Real.log_mul hZ.ne' (P.pos x).ne', Real.log_mul (hA x).ne' (prod_ne_zero_iff.mpr hp),
      Real.log_prod hp] at hh
    simp_rw [Real.log_sqrt (hv _ x).le, ← sum_div] at hh
    linarith
  have hc : Real.log Z = ∑ x, P.p x * Real.log Z := by rw [← Finset.sum_mul, P.total, one_mul]
  unfold entropy avgLog
  rw [hc, sum_comm (s := (univ : Finset I)), sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [he x, ← Finset.mul_sum]
  ring

/-- Restored bound with the full row distributions ν, with no lower bound on
any positive label weight. The left hand side is the original mass. -/
theorem restore (s : Finset X) {Z D θ : ℝ} (hZ : 0 < Z) (hD : 0 < D) (hθ : 0 < θ)
    (A : Ω → ℝ) (hA : ∀ x, 0 < A x)
    (hn : ∀ i l, 0 ≤ ν i l) (hv : ∀ i x, 0 < ν i (t i x)) (hs : ∀ i, ∑ l, ν i l ≤ 1)
    (hz : ∀ x, Z * P.p x = A x * ∏ i, Real.sqrt (ν i (t i x)))
    (hf : ∀ y, ∑ x ∈ atom d s y, (A x / D) ^ (2/θ) ≤ 1) :
    Real.log Z ≤ Real.log D + P.entropy - θ/2 * (P.entropy - P.H d s)
      - (∑ i, P.labelEntropy (t i))/2 := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    P.row_log_le (t i) (ν i) (hn i) (hv i) (hs i)
  rw [sum_neg_distrib] at hh
  rw [P.gibbs t ν hZ A hA hv hz]
  linarith [P.conditional_log_le d s A hA hD hθ hf]

end Bourgain.Law
