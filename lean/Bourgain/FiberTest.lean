import Bourgain.FiberField
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
noncomputable section
open Finset Filter MvPolynomial Function
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain.Fiber
open Ultrafield
variable {I J Y F σ : Type} [Field F] {u : Ultrafilter I} {v : Ultrafilter J}
  {a : I → J} {t : σ → I → F}

def atIndex (p : MvPolynomial σ (J → F)) (j : J) :=
  MvPolynomial.map (Pi.evalRingHom (fun _ => F) j) p

theorem test_eq_zero (p : MvPolynomial σ (J → F)) :
    MvPolynomial.map (mk (u := v) (F := fun _ => F)) p = 0 ↔
      ∀ᶠ j in v, atIndex p j = 0 := by
  constructor
  · intro hp
    have hh : ∀ᶠ j in v, ∀ m ∈ p.support, p.coeff m j = 0 := by
      apply (eventually_all_finite p.support.finite_toSet).mpr
      intro m _
      apply mk_eq_zero.mp
      rw [← coeff_map,hp,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    filter_upwards [hh] with j hj
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [atIndex,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    by_cases hm : m ∈ p.support
    · exact hj m hm
    · rw [notMem_support_iff.mp hm,map_zero]
  · intro hp
    refine MvPolynomial.ext _ _ fun m => ?_
    rw [coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
    apply mk_eq_zero.mpr
    filter_upwards [hp] with j hj
    have h := congrArg (fun q : MvPolynomial σ F => q.coeff m) hj
    simp only [atIndex,coeff_map,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at h
    exact h

theorem test_ne (p : MvPolynomial σ (J → F)) :
    MvPolynomial.map (mk (u := v) (F := fun _ => F)) p ≠ 0 ↔
      ∀ᶠ j in v, atIndex p j ≠ 0 := by
  rw [Ne,test_eq_zero,not_eventually,Ultrafilter.frequently_iff_eventually]

def Fresh (u : Ultrafilter I) (v : Ultrafilter J) (a : I → J) (t : σ → I → F) :=
  ∀ p : MvPolynomial σ (J → F), (∀ᶠ j in v, atIndex p j ≠ 0) →
    ∀ᶠ i in u, MvPolynomial.eval (fun k => t k i) (atIndex p (a i)) ≠ 0

theorem fresh_iff (ha : Tendsto a u v) :
    letI := (pull F ha).toAlgebra
    Fresh u v a t ↔ AlgebraicIndependent (FieldAt v F) (fun k => cls u (t k)) := by
  let := (pull F ha).toAlgebra
  have he (p : MvPolynomial σ (J → F)) :
      aeval (fun k => cls u (t k)) (MvPolynomial.map (mk (u := v)) p) =
        cls u (fun i => MvPolynomial.eval (fun k => t k i) (atIndex p (a i))) := by
    have hc : (algebraMap (FieldAt v F) (FieldAt u F)).comp mk =
        (mk (u := u) (F := fun _ => F)).comp (pre F a) :=
      RingHom.ext fun f => reindex_mk a ha f
    have hd : (fun i => MvPolynomial.eval (fun k => t k i) (atIndex p (a i))) =
        eval₂ (pre F a) t p := by
      funext i
      rw [atIndex,eval_map]
      exact (p.hom_eval₂ (pre F a) (Pi.evalRingHom (fun _ => F) i) t).symm
    rw [aeval_def,eval₂_map,hc,hd]
    exact (p.hom_eval₂ (pre F a) mk t).symm
  rw [algebraicIndependent_iff]
  constructor
  · intro h p hp
    obtain ⟨q,rfl⟩ := MvPolynomial.map_surjective (mk (u := v) (F := fun _ => F))
      mk_surjective p
    rw [he] at hp
    by_contra hn
    exact (mk_ne_zero.mpr (h q ((test_ne q).mp hn))) hp
  · intro h p hp
    apply mk_ne_zero.mp
    exact fun hh => (test_ne p).mpr hp (h _ ((he p).trans hh))

end Bourgain.Fiber
