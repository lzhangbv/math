import Bourgain.WeightedCircle
import Bourgain.ExtremeBlocks
open scoped ComplexConjugate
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


theorem Weight.constant (w : Weight g) (hw : 0 ≤ w.val (freeElt u)) :
    ∀ i j, w.val (tailElt u i) = w.val (tailElt u j) := by
  let a := w.val ∘ tailElt u
  let q := w.val (freeElt u)
  let S := univ.image a
  have hS : S.Nonempty := ⟨a R.first,mem_image_of_mem _ (mem_univ _)⟩
  let m := S.min' hS
  let M := S.max' hS
  have hm : m ∈ S := min'_mem _ _
  have hM : M ∈ S := max'_mem _ _
  have hl (i) : m ≤ a i := min'_le _ _ (mem_image_of_mem a (mem_univ i))
  have hu (i) : a i ≤ M := le_max' _ _ (mem_image_of_mem a (mem_univ i))
  by_cases he : m = M
  · intro i j
    change a i = a j
    linarith [hl i,hu i,hl j,hu j]
  have hpos : 0 < M-m := sub_pos.mpr (lt_of_le_of_ne (min'_le S M hM) he)
  have hneg : -q ≠ M-m := (lt_of_le_of_lt (neg_nonpos.mpr hw) hpos).ne
  obtain ⟨p,hk,h0⟩ := ((actual_score w (M-m)).and (actual_score w 0)).exists
  have hc := p.corr_cross a (M-m)
  change corr p.tail a (M-m) = score p.free q (M-m) at hk
  rw [hk,cross_top _ a hl hu] at hc
  simp only [score,ite_eq_right hpos.ne,ite_eq_right hneg,zero_add,add_zero] at hc
  have hq : q = M-m := by
    by_contra h
    rw [ite_eq_right h] at hc
    simp only [IntermediateField.coe_zero,zero_mul] at hc
    exact mul_ne_zero (p.block_nonzero hM)
      ((map_ne_zero (starRingEnd ℂ)).mpr (p.block_nonzero hm)) hc.symm
  rw [ite_eq_left hq] at hc
  have hz := p.corr_cross a 0
  change corr p.tail a 0 = score p.free q 0 at h0
  rw [h0] at hz
  have he' : crossSum (plane ∘ p.z) a 0 = (p.P.n : ℂ) + p.P.n := by
    rw [← hz]
    simp [score,hq,hpos.ne',add_mul,sub_ne_zero.mpr he]
  exact False.elim (p.impossible_blocks a hm hM he he' (hc.symm.trans (coord_cross p.hy)))

theorem free_same (g : Generic u) : Same g (freeElt u) 1 := by
  by_contra h
  obtain ⟨w,hw⟩ := exists_weight (regFree g) h
  have hc := w.constant (by rw [hw];norm_num)
  obtain ⟨p,hp⟩ := (actual_score w 1).exists
  rw [hw] at hp
  have hzero : corr p.tail (w.val ∘ tailElt u) 1 = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    exact ite_eq_right (by simp only [comp_apply,hc i j,sub_self];norm_num)
  rw [hzero] at hp
  have hh : (0 : QI) = p.free := by norm_num [score] at hp; exact hp
  exact p.free_ne hh.symm

theorem tail_first (u : Ultrafilter (Obs R)) : tailElt u R.first = 1 := by
  unfold tailElt cls
  rw [← map_one (mk (u := u) (F := fun _ => QI)),mk_eq_mk]
  exact Eventually.of_forall fun p => div_self (coord_ne p.P.hn (p.hz R.first))

theorem tail_same (g : Generic u) (i : Fin r) : Same g (tailElt u i) 1 := by
  by_contra h
  obtain ⟨w,hw⟩ := exists_weight (regTail g i) h
  have hf : w.val (freeElt u) = 0 :=
    (w.equal _ _ (regFree g).ne one_ne_zero (free_same g)).trans w.one
  have hh := w.constant hf.ge i R.first
  rw [hw,tail_first,w.one] at hh
  exact one_ne_zero hh

theorem factor_same (ha : Regular g a) (h : Same g a 1) :
    ∃ b ∈ moving g, ∃ l ∈ low g, b ≠ 0 ∧ l ≠ 0 ∧ a = b*l := by
  obtain ⟨l,hl,hn,hm⟩ := h
  rw [div_one] at hm
  exact ⟨a*l,hm,l⁻¹,inv_mem hl,mul_ne_zero ha.ne hn,inv_ne_zero hn,
    (mul_inv_cancel_right₀ hn _).symm⟩

/-- Simultaneous factorization for the actual normalized lattice tuple.
Here none denotes the ratio of the two free entries. -/
theorem ratio_rigidity (g : Generic u) (j : Option (Fin r)) :
    ∃ b ∈ moving g, ∃ l ∈ low g, b ≠ 0 ∧ l ≠ 0 ∧
      Option.elim j (freeElt u) (tailElt u) = b*l := by
  cases j with
  | none => exact factor_same (regFree g) (free_same g)
  | some j => exact factor_same (regTail g j) (tail_same g j)

end Bourgain.Adelic
