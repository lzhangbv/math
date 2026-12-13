import Bourgain.LabelProjection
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

/-- A generic counterexample would yield a projection which is both
algebraic and transcendental over the field of functions of the label. -/
theorem no_generic (g : Generic u) : False := by
  let A := FieldAt (u.map freeLabel) QI
  let φ := pull QI (freeLabel_map u)
  let := φ.toAlgebra
  have hB (b) (h : b ∈ (moving g).toSubfield) : b ∈ (algebraMap A (FieldAt u QI)).range := by
    obtain ⟨f,rfl⟩ := ((mem_moving g).mp h).1
    exact ⟨cls (u.map freeLabel) (f ∘ Prod.fst),rfl⟩
  have hq : freeElt u ∈ (algebraMap A (FieldAt u QI)).range :=
    ⟨cls (u.map freeLabel) Prod.snd,rfl⟩
  obtain ⟨d,hd,i,hi⟩ := detecting_derivation g
  let c (j : Fin r) := d (tailElt u j) / tailElt u j
  have hc (j) : c j ∈ moving g := hd.log_mem (tail_split g j)
  have ht := transcendental_line g c hc ⟨i,R.first,hi⟩
  have he : (∑ j, c j * tailElt u j) = d (∑ j, tailElt u j) := by
    rw [map_sum]
    exact sum_congr rfl fun j _ => div_mul_cancel₀ _ (regTail g j).ne
  rw [he] at ht
  obtain ⟨hx,hy⟩ := tail_nonzero g
  exact ht (circle_log A hd hB (tailElt u) (tail_split g)
    (ratio_rigidity g none) hq hx hy (tail_product u))

end Bourgain.Adelic

namespace Bourgain

/-- The two-free-summand arithmetic cover. -/
theorem theoremB : TheoremB := by
  by_contra h
  obtain ⟨_,_,_,g⟩ := generic_of_failure h
  exact Adelic.no_generic g

end Bourgain
