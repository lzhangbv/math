import Bourgain.EntropyRank
import Mathlib.Algebra.BigOperators.Field

/-! Shannon entropy on a finite positive support. Removing zero-mass outcomes
once makes every subsequent atom containing a sampled outcome positive. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ x, 0 < p x
  total : ∑ x, p x = 1

namespace Law
variable {Ω X Y : Type} [Fintype Ω] (P : Law Ω) (d : Ω → X → Y)

def atom (s : Finset X) (x : Ω) := univ.filter fun y => ∀ i ∈ s, d y i = d x i
def mass (s : Finset X) (x : Ω) := ∑ y ∈ atom d s x, P.p y
def H (s : Finset X) := ∑ x, P.p x * (-Real.log (P.mass d s x))

theorem mem_atom {s : Finset X} {x y : Ω} :
    y ∈ atom d s x ↔ ∀ i ∈ s, d y i = d x i := by simp [atom]

theorem self_mem (s : Finset X) (x : Ω) : x ∈ atom d s x := (mem_atom d).mpr fun _ _ => rfl

theorem atom_anti {s t : Finset X} (h : s ⊆ t) (x : Ω) : atom d t x ⊆ atom d s x :=
  fun _ hy => (mem_atom d).mpr fun i hi => (mem_atom d).mp hy i (h hi)

theorem mass_pos (s : Finset X) (x : Ω) : 0 < P.mass d s x :=
  sum_pos (fun y _ => P.pos y) ⟨x, self_mem d s x⟩

theorem mass_anti {s t : Finset X} (h : s ⊆ t) (x : Ω) : P.mass d t x ≤ P.mass d s x :=
  sum_le_sum_of_subset_of_nonneg (atom_anti d h x) (fun y _ _ => (P.pos y).le)

theorem mass_eq {s : Finset X} {x y : Ω} (hy : y ∈ atom d s x) :
    P.mass d s y = P.mass d s x := by
  have ha : atom d s y = atom d s x := by
    ext z
    rw [mem_atom, mem_atom]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [(mem_atom d).mp hy i hi]
  rw [mass, ha, mass]

theorem H_empty : P.H d ∅ = 0 := by simp [H, mass, atom, P.total]

theorem H_mono {s t : Finset X} (h : s ⊆ t) : P.H d s ≤ P.H d t :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (neg_le_neg (Real.log_le_log (P.mass_pos d t x) (P.mass_anti d h x))) (P.pos x).le

/-- Intersection of a t-atom and an (s + i)-atom is empty or a single
(t + i)-atom. Sum the conditional probabilities on that intersection. -/
theorem intersection_le {s t : Finset X} (i : X) (y z : Ω) :
    ∑ x ∈ atom d t y ∩ atom d (insert i s) z,
      P.p x / P.mass d (insert i t) x ≤ 1 := by
  let A := atom d t y ∩ atom d (insert i s) z
  by_cases h : A.Nonempty
  · obtain ⟨u,hu⟩ := h
    have hsub : A ⊆ atom d (insert i t) u := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
      obtain ⟨hu1,hu2⟩ := mem_inter.mp hu
      apply (mem_atom d).mpr
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ((mem_atom d).mp hx2 _ (mem_insert_self _ _)).trans
          ((mem_atom d).mp hu2 _ (mem_insert_self _ _)).symm
      · exact ((mem_atom d).mp hx1 _ hj).trans ((mem_atom d).mp hu1 _ hj).symm
    calc
      _ = ∑ x ∈ A, P.p x / P.mass d (insert i t) u :=
        sum_congr rfl fun x hx => by rw [P.mass_eq d (hsub hx)]
      _ ≤ ∑ x ∈ atom d (insert i t) u, P.p x / P.mass d (insert i t) u :=
        sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
          div_nonneg (P.pos x).le (P.mass_pos d _ _).le
      _ = 1 := by rw [← sum_div]; exact div_self (P.mass_pos d (insert i t) u).ne'
  · rw [show atom d t y ∩ atom d (insert i s) z = ∅ from not_nonempty_iff_eq_empty.mp h]
    simp

theorem mix_le {s t : Finset X} (hst : s ⊆ t) (i : X) (y : Ω) :
    ∑ x ∈ atom d t y, (P.p x / P.mass d (insert i t) x) * P.mass d (insert i s) x ≤
      P.mass d s y := by
  calc
    _ = ∑ x ∈ atom d t y, ∑ z ∈ atom d s y,
        if x ∈ atom d (insert i s) z then (P.p x / P.mass d (insert i t) x) * P.p z else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter]
      have he : (atom d s y).filter (fun z => x ∈ atom d (insert i s) z) =
          atom d (insert i s) x := by
        ext z
        rw [mem_filter, mem_atom, mem_atom, mem_atom]
        have hh := (mem_atom d).mp (atom_anti d hst y hx)
        exact ⟨fun h j hj => (h.2 j hj).symm, fun h =>
          ⟨fun j hj => (h j (mem_insert_of_mem hj)).trans (hh j hj), fun j hj => (h j hj).symm⟩⟩
      rw [he, ← Finset.mul_sum]; rfl
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun z _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, ← Finset.sum_mul]
      exact mul_le_of_le_one_left (P.pos z).le (P.intersection_le d (s := s) (t := t) i y z)

theorem ratio_le {s t : Finset X} (hst : s ⊆ t) (i : X) :
    ∑ x, P.p x * ((P.mass d t x * P.mass d (insert i s) x) /
      (P.mass d s x * P.mass d (insert i t) x)) ≤ 1 := by
  let f (x y : Ω) := P.p y / P.mass d s y *
      ((P.p x / P.mass d (insert i t) x) * P.mass d (insert i s) x)
  calc
    _ = ∑ x, ∑ y, if x ∈ atom d t y then f x y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]
      have he : univ.filter (fun y => x ∈ atom d t y) = atom d t x := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_atom, eq_comm]
      rw [he]
      have hf : ∑ y ∈ atom d t x, f x y = ∑ y ∈ atom d t x, P.p y / P.mass d s x *
          ((P.p x / P.mass d (insert i t) x) * P.mass d (insert i s) x) :=
        sum_congr rfl fun y hy => by unfold f; rw [P.mass_eq d (atom_anti d hst x hy)]
      rw [hf, ← Finset.sum_mul, ← sum_div]
      change _ = P.mass d t x / _ * _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by
      rw [sum_comm, ← P.total]
      refine sum_le_sum fun y _ => ?_
      rw [← sum_filter, show univ.filter (fun x => x ∈ atom d t y) = atom d t y by ext; simp]
      unfold f
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (P.mix_le d hst i y)
        (div_nonneg (P.pos y).le (P.mass_pos d s y).le)).trans_eq
          (div_mul_cancel₀ _ (P.mass_pos d s y).ne')

theorem H_diminishing {s t : Finset X} (hst : s ⊆ t) (i : X) :
    P.H d (insert i t) - P.H d t ≤ P.H d (insert i s) - P.H d s := by
  let r (x : Ω) := P.mass d t x * P.mass d (insert i s) x /
      (P.mass d s x * P.mass d (insert i t) x)
  have h : P.H d (insert i t) - P.H d t - (P.H d (insert i s) - P.H d s) ≤
      (∑ x, P.p x * r x) - ∑ x, P.p x := by
    unfold H
    simp only [← sum_sub_distrib]
    refine sum_le_sum fun x _ => ?_
    have h1 := P.mass_pos d t x
    have h2 := P.mass_pos d (insert i s) x
    have h3 := P.mass_pos d s x
    have h4 := P.mass_pos d (insert i t) x
    have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < r x from div_pos (mul_pos h1 h2) (mul_pos h3 h4)))
      (P.pos x).le
    unfold r at *
    rw [Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne', Real.log_mul h1.ne' h2.ne',
        Real.log_mul h3.ne' h4.ne'] at hl
    linarith
  rw [P.total] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr (P.ratio_le d hst i)))

def entropyRank : Rank X where
  H := P.H d
  empty := P.H_empty d
  mono := fun _ _ h => P.H_mono d h
  diminishing := fun _ _ h => P.H_diminishing d h

end Law
end Bourgain
