import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The entropy inequality of §4 for any normalized monotone submodular function.
Instead of choosing a chain order, compare gaps on nested subsets of coordinates. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

structure Rank (X : Type) where
  H : Finset X → ℝ
  empty : H ∅ = 0
  mono : ∀ ⦃s t⦄, s ⊆ t → H s ≤ H t
  diminishing : ∀ ⦃s t⦄, s ⊆ t → ∀ x, H (insert x t) - H t ≤ H (insert x s) - H s

namespace Rank
variable {X I : Type} [Fintype I] (F : Rank X) (R : I → Finset X)

def gain (x : X) (s : Finset X) : ℝ := F.H (insert x s) - F.H s

def gap (s : Finset X) : ℝ := (∑ i, F.H (s ∩ R i)) - 2 * F.H s

theorem gain_nonneg (x : X) (s : Finset X) : 0 ≤ F.gain x s :=
  sub_nonneg.mpr (F.mono (subset_insert _ _))

theorem gap_empty : F.gap R ∅ = 0 := by simp [gap, F.empty]

def rowGain (x : X) (s : Finset X) (i : I) : ℝ :=
  F.H (insert x s ∩ R i) - F.H (s ∩ R i)

omit [Fintype I] in
theorem rowGain_nonneg (x : X) (s : Finset X) (i : I) : 0 ≤ F.rowGain R x s i :=
  sub_nonneg.mpr (F.mono (inter_subset_inter_right (subset_insert x s)))

omit [Fintype I] in
theorem rowGain_eq {x : X} {i : I} (hi : x ∈ R i) (s : Finset X) :
    F.rowGain R x s i = F.gain x (s ∩ R i) := by
  have h : insert x s ∩ R i = insert x (s ∩ R i) := by ext; simp; grind
  rw [rowGain, h, gain]

omit [Fintype I] in
theorem gain_le_rowGain {x : X} {i : I} (hi : x ∈ R i) (s : Finset X) :
    F.gain x s ≤ F.rowGain R x s i := by
  rw [F.rowGain_eq R hi]
  exact F.diminishing inter_subset_left x

theorem gap_step {x : X} {i j : I} (_hi : x ∈ R i) (hj : x ∈ R j) (hne : i ≠ j)
    (s : Finset X) :
    F.gain x s + F.rowGain R x s i ≤ ∑ l, F.rowGain R x s l := by
  have h := sum_le_sum_of_subset_of_nonneg (s := {i,j}) (subset_univ _)
    (fun l _ _ => F.rowGain_nonneg R x s l)
  rw [sum_pair hne] at h
  linarith [F.gain_le_rowGain R hj s]

theorem gap_diff (x : X) (s : Finset X) :
    F.gap R (insert x s) - F.gap R s =
    (∑ l, F.rowGain R x s l) - 2 * F.gain x s := by
  unfold gap rowGain gain
  rw [sum_sub_distrib]
  ring

def Twice (R : I → Finset X) : Prop :=
  ∀ x, ∃ i j, x ∈ R i ∧ x ∈ R j ∧ i ≠ j

theorem gap_mono (ht : Twice R) {s t : Finset X} (hst : s ⊆ t) :
    F.gap R s ≤ F.gap R t := by
  have h : ∀ u : Finset X, F.gap R s ≤ F.gap R (u ∪ s) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert x u _ ih =>
      rw [insert_union]
      obtain ⟨i,j,hi,hj,hij⟩ := ht x
      exact ih.trans (by linarith [F.gap_diff R x (u ∪ s), F.gap_step R hi hj hij (u ∪ s),
        F.gain_le_rowGain R hi (u ∪ s)])
  simpa [union_eq_left.mpr hst] using h t

variable [Fintype X]
omit [Fintype X] in
theorem gap_nonneg (ht : Twice R) (s : Finset X) : 0 ≤ F.gap R s := by
  rw [← F.gap_empty R]
  exact F.gap_mono R ht (empty_subset _)

theorem loss_le_gap (ht : Twice R) {x : X} {i j : I}
    (hi : x ∈ R i) (hj : x ∈ R j) (hne : i ≠ j) (s : Finset X) :
    F.gain x (s ∩ R i) ≤ F.gain x s + F.gap R univ := by
  rw [← F.rowGain_eq R hi]
  linarith [F.gap_step R hi hj hne s, F.gap_diff R x s, F.gap_nonneg R ht s,
    F.gap_mono R ht (subset_univ (insert x s))]

/-- Each coordinate of U belongs to at least three rows. -/
def Triple (R : I → Finset X) (U : Finset X) : Prop :=
  ∀ x ∈ U, ∃ i j k, x ∈ R i ∧ x ∈ R j ∧ x ∈ R k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

omit [Fintype X] in
theorem high_le_gap (U : Finset X) (hu : Triple R U) : F.H U ≤ F.gap R U := by
  induction U using Finset.induction_on with
  | empty => simp [F.empty, gap_empty]
  | @insert x s hx ih =>
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := hu x (mem_insert_self _ _)
    have hs := ih (fun y hy => hu y (mem_insert_of_mem hy))
    have h := sum_le_sum_of_subset_of_nonneg (s := {i,j,k}) (subset_univ _)
      (fun l _ _ => F.rowGain_nonneg R x s l)
    rw [sum_insert (by simp [hij,hik]), sum_pair hjk] at h
    have ha := F.gain_le_rowGain R hi s
    have hb := F.gain_le_rowGain R hj s
    have hc := F.gain_le_rowGain R hk s
    have he := F.gap_diff R x s
    unfold gain at ha hb hc he
    linarith

/-- For the remaining coordinates choose two rows whose only intersection
outside U is the given coordinate. -/
def SharedPairs (R : I → Finset X) (U : Finset X) : Prop :=
  ∀ x, x ∉ U → ∃ i j, x ∈ R i ∧ x ∈ R j ∧ i ≠ j ∧
    ∀ y ∈ R i, y ∈ R j → y ≠ x → y ∈ U

theorem pair_loss (ht : Twice R) (U : Finset X) (hp : SharedPairs R U)
    {x : X} (hx : x ∉ U) :
    F.gain x U ≤ F.gain x (univ.erase x) + 2 * F.gap R univ := by
  obtain ⟨i,j,hi,hj,hij,hs⟩ := hp x hx
  let A := U ∪ (R i).erase x
  have ha : A ∩ R j ⊆ U := by unfold A; grind
  have hb : univ.erase x ∩ R i ⊆ A := by unfold A; grind
  have he : F.gain x U ≤ F.gain x (A ∩ R j) := F.diminishing ha x
  have hf : F.gain x A ≤ F.gain x (univ.erase x ∩ R i) := F.diminishing hb x
  linarith [F.loss_le_gap R ht hj hi hij.symm A, F.loss_le_gap R ht hi hj hij (univ.erase x)]

omit [Fintype X] in
theorem subadd (U E : Finset X) :
    F.H (E ∪ U) ≤ F.H U + ∑ x ∈ E, F.gain x U := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert x E hx ih =>
    rw [insert_union, sum_insert hx]
    have h : F.gain x (E ∪ U) ≤ F.gain x U := F.diminishing subset_union_right x
    unfold gain at *
    linarith

/-- The full inequality for shared coordinates, including the factor 1+2M. -/
theorem shared_entropy (ht : Twice R) (U : Finset X) (hu : Triple R U)
    (hp : SharedPairs R U) :
    F.H univ ≤ (1 + 2 * ((univ \ U).card : ℝ)) * F.gap R univ +
      ∑ x ∈ univ \ U, F.gain x (univ.erase x) := by
  have h := F.subadd U (univ \ U)
  rw [sdiff_union_of_subset (subset_univ U)] at h
  have h1 := (F.high_le_gap R U hu).trans (F.gap_mono R ht (subset_univ U))
  have h2 := sum_le_sum (s := univ \ U) fun x hx => F.pair_loss R ht U hp (mem_sdiff.mp hx).2
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h2
  linarith

end Rank
end Bourgain
