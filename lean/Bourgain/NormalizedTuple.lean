import Bourgain.LowRoots
import Bourgain.RatioRigidity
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


theorem tail_product (u : Ultrafilter (Obs R)) :
    (∑ i, tailElt u i) * (∑ j, (tailElt u j)⁻¹) =
      1 + 1 + freeElt u + (freeElt u)⁻¹ := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum,← div_eq_mul_inv]
  exact generic_circle u

theorem pair_coord (w : Obs R) : coord (w.x+w.y) ≠ 0 := by
  intro he
  apply w.pair_ne
  apply plane_injective
  rw [← coord_complex,he,map_zero,IntermediateField.coe_zero]

theorem pair_factor (w : Obs R) : w.free + 1 = coord (w.x+w.y) / coord w.y := by
  rw [map_add,add_div,div_self (coord_ne w.P.hn w.hy)]
  rfl

theorem pair_nonzero (u : Ultrafilter (Obs R)) : freeElt u + 1 ≠ 0 := by
  unfold freeElt cls
  rw [← map_one (mk (u := u) (F := fun _ => QI)),← map_add,mk_ne_zero]
  exact Eventually.of_forall fun w => show w.free + 1 ≠ 0 by
    rw [pair_factor]; exact div_ne_zero (pair_coord w) (coord_ne w.P.hn w.hy)

theorem tail_nonzero (g : Generic u) :
    (∑ i, tailElt u i) ≠ 0 ∧ (∑ j, (tailElt u j)⁻¹) ≠ 0 := by
  apply mul_ne_zero_iff.mp
  rw [tail_product,show 1 + 1 + freeElt u + (freeElt u)⁻¹ =
    (freeElt u+1)^2 / freeElt u by
      field_simp [(regFree g).ne]; ring]
  exact div_ne_zero (pow_ne_zero _ (pair_nonzero u)) (regFree g).ne

theorem tail_sum_coord (w : Obs R) :
    ∑ i, coord (w.z i) = -coord (w.x+w.y) := by
  have h := congrArg coord w.valid.sum
  rw [map_zero,map_add,map_sum] at h
  exact eq_neg_of_add_eq_zero_right h

def normalized (w : Obs R) (i : Fin (r+2)) := coord (w.entry i) / coord (w.z R.first)

theorem normalize_y (w : Obs R) :
    normalized w (Fin.succ 0) = -(∑ i, w.tail i)/(w.free+1) := by
  have he : ∑ i, w.tail i = -coord (w.x+w.y) / coord (w.z R.first) := by
    unfold Obs.tail
    rw [← sum_div,tail_sum_coord];rfl
  rw [he,pair_factor,neg_div (coord _) _,neg_neg]
  have ey : normalized w (Fin.succ 0) = coord w.y / coord (w.z R.first) := by
    simp [normalized,Obs.entry,joinTuple]
  rw [ey]
  field_simp [pair_coord w,coord_ne w.P.hn w.hy,coord_ne w.P.hn (w.hz R.first)]
  exact (div_self (pair_coord w)).symm

theorem normalize_x (w : Obs R) :
    normalized w 0 = w.free * normalized w (Fin.succ 0) := by
  simp [normalized,Obs.entry,joinTuple,Obs.free,div_mul_div_cancel₀ (coord_ne w.P.hn w.hy)]

theorem normalized_low (hf : freeElt u ∈ low g) (ht : ∀ i, tailElt u i ∈ low g)
    (i : Fin (r+2)) : cls u (fun w => normalized w i) ∈ low g := by
  have hy : cls u (fun w => normalized w (Fin.succ 0)) ∈ low g := by
    have he : (fun w : Obs R => normalized w (Fin.succ 0)) =
        -(∑ i, fun w => w.tail i)/(Obs.free + 1) := by
      funext w
      simp only [Pi.div_apply,Pi.neg_apply,Finset.sum_apply,Pi.add_apply,Pi.one_apply]
      exact normalize_y w
    rw [he,cls,mk_div,map_add,map_one,map_neg,map_sum]
    exact div_mem (neg_mem (sum_mem fun i _ => ht i)) (add_mem hf (one_mem _))
  refine Fin.cases ?_ (fun j => Fin.cases hy (fun k => ?_) j) i
  · have he : (fun w : Obs R => normalized w 0) =
        Obs.free * (fun w => normalized w (Fin.succ 0)) := funext normalize_x
    rw [he,cls,map_mul]
    exact mul_mem hf hy
  · simpa only [normalized,Obs.entry,joinTuple,Fin.cons_succ] using
      (show cls u (fun w => coord (w.z k) / coord (w.z R.first)) ∈ low g from ht k)

end Bourgain.Adelic
