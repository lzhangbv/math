import Bourgain.MovingField
import Bourgain.RelativeDerivative
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open MvPolynomial


/- Algebraic independence over the height-bounded moving field
persists over the full field of sequences from the pools. -/
set_option maxHeartbeats 700000 in
theorem moving_fresh (g : Generic u) (t : I → Obs R → QI) (ht : ∀ j, Growth u (t j))
    (hi : AlgebraicIndependent (moving g) (fun j => cls u (t j))) :
    Fresh u (u.map Obs.P) Obs.P t := by
  let φ := pull QI (pool_map u)
  let := φ.toAlgebra
  apply (fresh_iff (pool_map u)).mpr
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hn
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hn)
  let s := p.support.erase m
  let f (d : I →₀ ℕ) := ∏ i ∈ d.support, cls u (t i) ^ d i
  have hf (d) : f d ∈ bddHeight g.scale :=
    prod_mem fun i _ => pow_mem ((growth_iff g).mp (ht i)) _
  have h0 : φ (p.coeff m) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr (mem_support_iff.mp hm)
  have hsum : φ (p.coeff m) * f m + (∑ d ∈ s, φ (p.coeff d) * f d) = 0 := by
    rw [aeval_def,eval₂_eq,← add_sum_erase _ _ hm] at hp
    exact hp
  let a (d : I →₀ ℕ) := -(p.coeff m)⁻¹ * p.coeff d
  have he : ∑ d ∈ s, φ (a d) * f d = f m := by
    simp only [a,map_mul,map_neg,map_inv₀,mul_assoc,← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right hsum,neg_mul_neg,inv_mul_cancel_left₀ h0]
  obtain ⟨b,hb⟩ := moving_solution g s f (f m) a (fun d _ => hf d) (hf m) he
  let q : MvPolynomial I (moving g) := ∑ d ∈ s, monomial d (b d)
  have hq : q = monomial m 1 := by
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    simp only [q,map_sum,aeval_monomial,map_one,one_mul]
    exact hb
  have hcoeff : AddMonoidAlgebra.coeff q m = 0 := by
    rw [show q = ∑ d ∈ s, monomial d (b d) from rfl,MvPolynomial.coeff_sum]
    exact sum_eq_zero fun d hd => by simp [MvPolynomial.coeff_monomial,(mem_erase.mp hd).1]
  simp only [hq,MvPolynomial.coeff_monomial,ite_true] at hcoeff
  exact one_ne_zero hcoeff

end Bourgain.Adelic
