import OAI.NumberTheory.Vojta.ValuativeCriterion
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
noncomputable section
open Finset Function 
open scoped Classical
namespace Bourgain.Jets
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem higher (D : Derivation k E E) (x y : E) (n : ℕ) :
    D^[n] (x*y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := E) (fun i j => D^[i] x * D^[j] y) n]
    simp only [iterate_succ_apply', ih, map_sum, map_nsmul, D.leibniz, smul_eq_mul,
      smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

variable {A : Type} [Field A] [Algebra A E] (O : ValuationSubring E)
  (ho : ∀ a : A, algebraMap A E a ∈ O)

include ho in
theorem trivial_on {x : E} (hx : x ∈ (algebraMap A E).range) (hn : x ≠ 0) :
    O.valuation x = 1 := by
  obtain ⟨a,rfl⟩ := hx
  have h := (O.valuation_le_one_iff _).mpr (ho a⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ (by exact pos_iff_ne_zero.mpr ((map_ne_zero O.valuation).mpr hn))] at h
  exact le_antisymm ((O.valuation_le_one_iff _).mpr (ho a)) h

include ho in
theorem first_max (f : ℕ → E) (h : (Submodule.span A (Set.range f)).FG) :
    ∃ n, (∀ i, O.valuation (f i) ≤ O.valuation (f n)) ∧
      ∀ i < n, O.valuation (f i) < O.valuation (f n) := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  have H : ∃ n, ∀ i, O.valuation (f i) ≤ O.valuation (f n) := by
    obtain ⟨x,hx,hmax⟩ := (insert (f 0) s).exists_max_image O.valuation (insert_nonempty ..)
    obtain ⟨n,rfl⟩ : x ∈ Set.range f := by
      rcases mem_insert.mp hx with rfl | hh
      · exact ⟨0,rfl⟩
      · exact hs hh
    refine ⟨n,fun i => ?_⟩
    have hi : f i ∈ Submodule.span A (s : Set E) := by
      rw [← he]; exact Submodule.subset_span (Set.mem_range_self i)
    generalize f i = y at hi ⊢
    induction hi using Submodule.span_induction with
    | mem x hx => exact hmax x (mem_insert_of_mem hx)
    | zero => simp
    | add x y _ _ hx hy => exact (O.valuation.map_add x y).trans (max_le hx hy)
    | smul a x _ hx =>
      rw [Algebra.smul_def,map_mul]
      exact (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (ho a))).trans hx
  refine ⟨Nat.find H,Nat.find_spec H,fun i hi => lt_of_not_ge fun he' => ?_⟩
  exact Nat.find_min H hi fun j => (Nat.find_spec H j).trans he'

end Bourgain.Jets
