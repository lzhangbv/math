import Bourgain.DisjointFields
import Bourgain.JetSpan
import Bourgain.LowRoots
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

open Bourgain.Jets

theorem detect {a : FieldAt u QI} (hf : Split (moving g).toSubfield (low g) a)
    (ha : a ∉ low g) :
    ∃ d : Derivation (common g) (FieldAt u QI) (FieldAt u QI),
      Adapted d (moving g).toSubfield (low g) ∧ d a ≠ 0 := by
  obtain ⟨b,hb,l,hl,_,hl',rfl⟩ := hf
  let t : moveExt g := ⟨b,hb⟩
  have ht : Transcendental (common g) t := by
    intro h
    have he : IsAlgebraic (common g) b :=
      (h.isIntegral.map (moveExt g).val).isAlgebraic
    have hb' := low_of_alg (g := g) (fun c : common g => c.property.2) he
    exact ha (mul_mem hb' hl)
  have hi : AlgebraicIndependent (common g) (fun _ : Unit => t) :=
    (algebraicIndependent_singleton_iff ()).mpr ht
  obtain ⟨d,hd⟩ := exists_derivation hi (fun _ => (1 : moveExt g))
  obtain ⟨D,hD,hL⟩ := (fields_disjoint g).liftDeriv d
  have hB : ∀ b ∈ (moving g).toSubfield, D b ∈ (moving g).toSubfield := by
    intro x hx
    rw [show D x = ↑(d ⟨x,hx⟩) from hD ⟨x,hx⟩]
    exact (d ⟨x,hx⟩).property
  refine ⟨D,⟨hB,hL⟩,?_⟩
  have h1 : D b = 1 := (hD t).trans (by rw [hd ()]; rfl)
  rw [D.leibniz,hL l hl,h1,smul_zero,zero_add,smul_eq_mul,mul_one]
  exact hl'

end Bourgain.Adelic
