import Bourgain.Detection
import Bourgain.NormalizedTuple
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

open Polynomial Bourgain.Jets

theorem free_low (ht : ∀ i, tailElt u i ∈ low g) : freeElt u ∈ low g := by
  let b := (∑ i, tailElt u i) * (∑ i, (tailElt u i)⁻¹) - (1+1)
  have hb : b ∈ low g := sub_mem (mul_mem (sum_mem fun i _ => ht i)
    (sum_mem fun i _ => inv_mem (ht i))) (add_mem (one_mem _) (one_mem _))
  have he : b = freeElt u + (freeElt u)⁻¹ := by unfold b; rw [tail_product]; ring
  let p : Polynomial (low g) := X^2 - C ⟨b,hb⟩ * X + 1
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg (Polynomial.eval 0) h
    simp [p] at h'
  apply low_of_alg (fun a : low g => a.property)
  refine ⟨p,hp,?_⟩
  simp only [p,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_one]
  change freeElt u ^ 2 - b * freeElt u + 1 = 0
  rw [he,add_mul,inv_mul_cancel₀ (regFree g).ne]
  ring

theorem high_tail (g : Generic u) : ∃ i, tailElt u i ∉ low g := by
  by_contra! ht
  have hn := normalized_low (free_low ht) ht
  let a (i : Fin (r+2)) (w : Obs R) := coord (w.entry i)
  have hs (i j) : Small u (fun w => a i w / a j w) := by
    apply (cls_low g _).mp
    have he : (fun w : Obs R => a i w / a j w) =
        (fun w => normalized w i) / (fun w => normalized w j) := by
      funext w
      rw [Pi.div_apply,normalized,normalized,div_div_div_cancel_right₀
        (coord_ne w.P.hn (w.hz R.first))]
    rw [he,cls,mk_div]
    exact div_mem (hn i) (hn j)
  have he : ∀ᶠ w in u, ∀ i j, height (a i w / a j w) ≤ (R.c/2) * w.P.H :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hs i j _ (half_pos R.hc)
  obtain ⟨w,hw⟩ := he.exists
  obtain ⟨i,j,hij⟩ := w.valid.2.2.1
  have h := hw i j
  unfold a Obs.entry at h
  rw [height_coord w.P.hn (w.valid.1 i) (w.valid.1 j)] at h
  exact (mul_lt_mul_of_pos_right (half_lt_self R.hc) (zero_lt_one.trans_le w.P.hH)).not_ge
    (hij.trans h)

theorem tail_split (g : Generic u) (i : Fin r) :
    Split (moving g).toSubfield (low g) (tailElt u i) := ratio_rigidity g (some i)

theorem detecting_derivation (g : Generic u) :
    ∃ d : Derivation (common g) (FieldAt u QI) (FieldAt u QI),
      Adapted d (moving g).toSubfield (low g) ∧
      ∃ i, d (tailElt u i) / tailElt u i ≠ d (tailElt u R.first) / tailElt u R.first := by
  obtain ⟨i,hi⟩ := high_tail g
  obtain ⟨d,hd,h⟩ := detect (tail_split g i) hi
  refine ⟨d,hd,i,?_⟩
  rw [tail_first,d.map_one_eq_zero,zero_div]
  exact div_ne_zero h (regTail g i).ne

end Bourgain.Adelic
