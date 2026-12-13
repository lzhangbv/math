import OAI.NumberTheory.Transcendence.Fields.Disjoint
import Bourgain.Separation
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open OAI.NumberTheory.Transcendence.Fields
variable {D : Type} [Fintype D]
variable {g : Generic u} {s : Finset I} {z : I → FieldAt u QI}


def common (g : Generic u) : Subfield (FieldAt u QI) := (moving g).toSubfield ⊓ low g

def moveExt (g : Generic u) : IntermediateField (common g) (FieldAt u QI) :=
  (moving g).toSubfield.toIntermediateField fun x => x.property.1

def lowExt (g : Generic u) : IntermediateField (common g) (FieldAt u QI) :=
  (low g).toIntermediateField fun x => x.property.2

theorem no_low_relation {v : I → FieldAt u QI}
    (hv : ∀ i, v i ∈ moving g) (hi : LinearIndependent (common g) v) :
    LinearIndependent (lowExt g) v := by
  rw [linearIndependent_iff']
  intro s f hs j hj
  by_contra hn
  let a : I → FieldAt u QI := fun i => f i
  let z := fun i => a i * v i
  let d := fun i => if i = j then (1 : FieldAt u QI) else 0
  let S := s.filter (fun i => a i ≠ 0)
  have hj' : j ∈ S := mem_filter.mpr ⟨hj,fun h => hn (Subtype.ext h)⟩
  have hz (i) (h : i ∈ S) : Regular g (z i) :=
    (Regular.of_low (g := g) (a := a i) (f i).property (mem_filter.mp h).2).mul
      (Regular.of_moving (hv i) (hi.ne_zero i))
  have h0 : ∑ i ∈ S, z i = 0 := by
    change ∑ i ∈ s, z i = 0 at hs
    apply Eq.trans _ hs
    refine sum_subset (filter_subset _ _) fun i hl he => ?_
    have hh : a i = 0 := by_contra fun hh => he (mem_filter.mpr ⟨hl,hh⟩)
    simp [z,hh]
  have h1 : ∑ i ∈ S, d i * z i ≠ 0 := by
    simpa [d,ite_mul,hj'] using (hz j hj').ne
  obtain ⟨t,b,ht,hb,h0',h1',hm⟩ := extract_relation S z d hz h0 h1
  obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr (show t ≠ ∅ by
    intro he;rw [he,sum_empty] at h1';exact h1' rfl)
  let l (i) := b i * a i
  have hl (i) (h : i ∈ t) : l i ∈ low g :=
    mul_mem (hb i h).1 (show a i ∈ low g from (f i).property)
  have hn' (i) (h : i ∈ t) : l i ≠ 0 :=
    mul_ne_zero (hb i h).2 (mem_filter.mp (ht h)).2
  have hc (i) (h : i ∈ t) : l i / l k ∈ common g := by
    have hr : l i / l k ∈ low g := div_mem (hl i h) (hl k hk)
    refine ⟨?_,hr⟩
    have he := hm i h k hk
    change b i * (a i * v i) / (b k * (a k * v k)) ∈ moving g at he
    rw [← mul_assoc,← mul_assoc (b k),mul_div_mul_comm] at he
    have hf := div_mem he (div_mem (hv i) (hv k))
    rw [mul_div_cancel_right₀ _ (div_ne_zero (hi.ne_zero _) (hi.ne_zero _))] at hf
    exact hf
  let c (i) : common g := if h : i ∈ t then ⟨_,hc i h⟩ else 0
  have he : ∑ i ∈ t, c i • v i = 0 := by
    rw [← show (∑ i ∈ t, b i * z i) / l k = 0 by rw [h0',zero_div],sum_div]
    refine sum_congr rfl fun i h => ?_
    rw [show c i = ⟨_,hc i h⟩ from dite_eq_left h]
    change l i / l k * v i = b i * (a i * v i) / l k
    rw [div_mul_eq_mul_div,← mul_assoc]
  have he' := congrArg (fun x : common g => (x : FieldAt u QI))
    (linearIndependent_iff'.mp hi t c he k hk)
  rw [show c k = ⟨_,hc k hk⟩ from dite_eq_left hk] at he'
  exact div_ne_zero (hn' k hk) (hn' k hk) he'

theorem fields_disjoint (g : Generic u) : (lowExt g).AlgebraicDisjoint (moveExt g) := by
  let v := Module.Free.chooseBasis (common g) (moveExt g)
  apply IntermediateField.AlgebraicDisjoint.symm
  apply IntermediateField.LinearDisjoint.algebraicDisjoint
  apply IntermediateField.LinearDisjoint.of_basis_left v
  exact no_low_relation (g := g) (fun i => (v i).property)
    (v.linearIndependent.map' (moveExt g).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (moveExt g).val.injective))

end Bourgain.Adelic
