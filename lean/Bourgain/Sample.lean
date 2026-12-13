import Bourgain.Order

/-! A sample still consists of actual ordered tuples. Its probability is
proportional to the original product, before division by the row norms. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
open Pattern
variable {r n : ℕ} {B T : Type} [Fintype B] [Fintype T]
  {a : Circle n → ℝ} {R : Regime r}

structure Retained (R : Regime r) {n : ℕ} (a : Circle n → ℝ) (B T : Type)
    [Fintype B] [Fintype T] where
  hn : 0 < n
  ha : a ∈ evenUnit n
  o : Circle n
  H : ℝ
  hH : 1 ≤ H
  X : T → Fin (r+2) → Circle n
  inj : Function.Injective X
  lab : Circle n → Finset B
  paired : Paired (fun i x => lab (X x i))
  P : Law T
  Z : ℝ
  hZ : 0 < Z
  orig : ∀ x, Z * P.p x = ∏ i, a (X x i)
  nd : ∀ x, Nondegenerate (point ∘ X x)
  wide : ∀ x, Wide R.c H (X x)
  bound : ∀ x i, circleDistance (point (X x i)) (point o) ≤ R.C * H / 2
  sets : Fin (r+2) → Finset B → ℕ → Finset ℕ
  prime : ∀ i l s p, p ∈ sets i l s → Nat.Prime p
  weight : ∀ x s, ∑ i, primeWeight (sets i (lab (X x i)) s) ≤ R.A s * H
  tail : ∀ x s, ∑ i, primeWeight (primeSupport (point (X x i)) (point o) \
    sets i (lab (X x i)) s) ≤ R.η s * H

namespace Retained
variable (S : Retained R a B T)
def t (i : Fin (r+2)) (x : T) := S.lab (S.X x i)
abbrev Group := Joint S.t
def tag := read S.t
def measure := S.P.push (project S.t) (onto S.t)
def preimage {Ω : Type} (g : T → Ω) (w : Ω) := univ.filter fun x => g x = w
def cell (w : S.Group) := preimage (project S.t) w
def mass (l : Finset B) := ∑ y ∈ univ.filter (fun y => S.lab y = l), a y ^ 2
def vec (l : Finset B) (y : Circle n) := if S.lab y = l then a y / Real.sqrt (S.mass l) else 0
def normalized (x : T) := ∏ i, S.vec (S.t i x) (S.X x i)

theorem in_cell {w : S.Group} {x : T} (hx : x ∈ S.cell w) (i : Fin (r+2)) :
    S.t i x = S.tag i w := by
  simp only [cell,preimage,mem_filter] at hx
  rw [← hx.2]
  rfl

theorem mass_nn (l : Finset B) : 0 ≤ S.mass l := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_sum : ∑ l, S.mass l ≤ 1 :=
  ((sum_fiberwise univ S.lab (fun y => a y ^ 2)).trans S.ha.2.2).le

theorem mass_pos (i : Fin (r+2)) (w : S.Group) : 0 < S.mass (S.tag i w) := by
  obtain ⟨x,rfl⟩ := onto S.t w
  have h : 0 < ∏ i, a (S.X x i) := (S.orig x) ▸ mul_pos S.hZ (S.P.pos x)
  have hn : a (S.X x i) ≠ 0 := fun he => h.ne' (prod_eq_zero (mem_univ i) he)
  exact (sq_pos_of_ne_zero hn).trans_le (single_le_sum (f := fun y => a y ^ 2)
    (fun y _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _,rfl⟩))

theorem vec_nn (l : Finset B) (y : Circle n) : 0 ≤ S.vec l y := by
  unfold vec
  split
  · exact div_nonneg (S.ha.1 _) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem vec_unit (i : Fin (r+2)) (w : S.Group) : ∑ y, S.vec (S.tag i w) y ^ 2 = 1 := by
  let l := S.tag i w
  have hp : 0 < S.mass l := S.mass_pos i w
  calc
    _ = ∑ y, (if S.lab y = l then a y ^ 2 else 0) / S.mass l := by
      apply sum_congr rfl
      intro y _
      change S.vec l y ^ 2 = _
      unfold vec
      split <;> simp [div_pow,Real.sq_sqrt hp.le]
    _ = _ := by rw [← sum_div,← sum_filter];exact div_self hp.ne'

theorem norm_nn (x : T) : 0 ≤ S.normalized x := prod_nonneg fun _ _ => S.vec_nn _ _

theorem normalize (w : S.Group) : S.Z * S.measure.p w =
    (∑ x ∈ S.cell w, S.normalized x) * ∏ i, Real.sqrt (S.mass (S.tag i w)) := by
  change S.Z * (∑ x ∈ S.cell w, S.P.p x) = _
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [S.orig,normalized,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [S.in_cell hx i,vec,ite_eq_left (show S.lab (S.X x i) = S.tag i w from S.in_cell hx i),
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr (S.mass_pos i w)).ne']

theorem positive (w : S.Group) : 0 < ∑ x ∈ S.cell w, S.normalized x :=
  pos_of_mul_pos_left (by rw [← S.normalize]; exact mul_pos S.hZ (S.measure.pos w))
    (prod_nonneg fun i _ => Real.sqrt_nonneg (S.mass (S.tag i w)))

end Retained
end Bourgain
