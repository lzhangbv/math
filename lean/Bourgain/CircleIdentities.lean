import Bourgain.Observation
noncomputable section
open Finset Filter Function Bourgain.Gauss
open scoped Classical ComplexConjugate
namespace Bourgain
variable {r : ℕ} {R : Regime r} {I : Type} [Fintype I]

def corr {F : Type} [AddCommMonoid F] [Div F] (z : I → F) (w : I → ℚ) (k : ℚ) : F :=
  ∑ i, ∑ j, if w i - w j = k then z i / z j else 0

def crossSum (z : I → ℂ) (w : I → ℚ) (k : ℚ) : ℂ :=
  ∑ i, ∑ j, if w i - w j = k then z i * conj (z j) else 0

theorem coord_cross {x y : Freq} {n : ℕ} (hy : radius y = n) :
    ((coord x / coord y : QI) : ℂ) * n = plane x * conj (plane y) := by
  by_cases h : n = 0
  · have h₀ : plane y = 0 := by
      have he := plane_norm y
      rw [hy,h] at he
      simpa using he
    simp [h,h₀]
  have hn : plane y ≠ 0 := by
    have he := plane_norm y
    rw [hy,Int.cast_natCast] at he
    exact left_ne_zero_of_mul (he.trans_ne (Nat.cast_ne_zero.mpr h))
  simp only [IntermediateField.coe_div,coord_complex]
  have he := plane_norm y
  rw [hy,Int.cast_natCast] at he
  rw [← he,← mul_assoc,div_mul_cancel₀ _ hn]

namespace Obs

variable (w : Obs R)

theorem free_ne : w.free ≠ 0 :=
  div_ne_zero (coord_ne w.P.hn w.hx) (coord_ne w.P.hn w.hy)
theorem tail_ne (i) : w.tail i ≠ 0 :=
  div_ne_zero (coord_ne w.P.hn (w.hz _)) (coord_ne w.P.hn (w.hz _))

theorem tail_div (i j) : w.tail i / w.tail j = coord (w.z i) / coord (w.z j) := by
  rw [tail,tail,div_div_div_cancel_right₀ (coord_ne w.P.hn (w.hz _))]

theorem corr_cross (a : Fin r → ℚ) (k : ℚ) :
    ((corr w.tail a k : QI) : ℂ) * w.P.n = crossSum (plane ∘ w.z) a k := by
  simp only [corr,crossSum,comp_apply,tail_div,IntermediateField.coe_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · exact coord_cross (w.hz j)
  · simp

theorem circle_complex :
    (∑ i, ∑ j, plane (w.z i) * conj (plane (w.z j))) =
      plane w.x * conj (plane w.x) + plane w.y * conj (plane w.y) +
      plane w.x * conj (plane w.y) + plane w.y * conj (plane w.x) := by
  have he := congrArg plane w.valid.sum
  rw [map_zero,map_add,map_add,map_sum] at he
  simp only [← Finset.mul_sum,← Finset.sum_mul,← map_sum,eq_neg_of_add_eq_zero_right he,
    map_neg,map_add]
  ring

theorem circle :
    ∑ i, ∑ j, w.tail i / w.tail j = 1 + 1 + w.free + w.free⁻¹ := by
  apply (algebraMap QI ℂ).injective
  apply mul_right_cancel₀ (show (w.P.n : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.ne_of_gt w.P.hn))
  have he := w.circle_complex
  rw [plane_norm,plane_norm,w.hx,w.hy,Int.cast_natCast] at he
  simp only [map_add,map_one,map_sum,Finset.sum_mul,add_mul,one_mul,free,inv_div,tail_div]
  refine (sum_congr rfl (fun i _ => sum_congr rfl fun j _ => coord_cross (x := w.z i)
    (w.hz j))).trans (he.trans ?_)
  rw [show algebraMap QI ℂ (coord w.x / coord w.y) * w.P.n =
    plane w.x * conj (plane w.y) from coord_cross w.hy,
    show algebraMap QI ℂ (coord w.y / coord w.x) * w.P.n =
    plane w.y * conj (plane w.x) from coord_cross w.hx]

def tailSet (s : Finset (Fin r)) : Finset (Fin (r+2)) :=
  s.image fun i => i.succ.succ

theorem zero_off (s : Finset (Fin r)) : 0 ∉ tailSet s := by simp [tailSet]
theorem one_off (s : Finset (Fin r)) : (Fin.succ 0) ∉ tailSet s := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact Fin.succ_ne_zero i (Fin.succ_injective _ hi)
theorem tailSet_sum (s : Finset (Fin r)) :
    ∑ i ∈ tailSet s, w.entry i = ∑ i ∈ s, w.z i := by
  rw [tailSet,sum_image]
  · simp [entry,joinTuple]
  · exact ((Fin.succ_injective _).comp (Fin.succ_injective _)).injOn

theorem tail_nonzero (s : Finset (Fin r)) (hs : s.Nonempty) :
    ∑ i ∈ s, plane (w.z i) ≠ 0 := by
  rw [← map_sum,(map_ne_zero_iff plane plane_injective),← w.tailSet_sum]
  exact w.valid.2.1.2 _ (hs.image _) (fun h => zero_off s (h.symm ▸ mem_univ _))

theorem tail_not_x (s : Finset (Fin r)) :
    plane w.x + ∑ i ∈ s, plane (w.z i) ≠ 0 := by
  have hne : insert 0 (tailSet s) ≠ univ := by
    intro h
    have hh : Fin.succ 0 ∈ insert 0 (tailSet s) := h.symm ▸ mem_univ _
    exact (one_off s) ((mem_insert.mp hh).resolve_left (Fin.succ_ne_zero _))
  have hh : ∑ i ∈ insert 0 (tailSet s), w.entry i ≠ 0 :=
    w.valid.2.1.2 _ (insert_nonempty _ _) hne
  rw [sum_insert (zero_off _),w.tailSet_sum] at hh
  rw [← map_sum,← map_add,(map_ne_zero_iff plane plane_injective)]
  exact hh

end Obs
end Bourgain
