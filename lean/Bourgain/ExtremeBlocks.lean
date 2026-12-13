import Bourgain.CircleIdentities
noncomputable section
open Finset Filter Function Bourgain.Gauss
open scoped Classical ComplexConjugate
namespace Bourgain
variable {r : ℕ} {R : Regime r} {I : Type} [Fintype I]

def circleBlock (z : I → ℂ) (a : I → ℚ) (b : ℚ) : ℂ :=
  ∑ i ∈ univ.filter (fun i => a i = b), z i

theorem sum_blocks (z : I → ℂ) (a : I → ℚ) :
    ∑ l ∈ univ.image a, circleBlock z a l = ∑ i, z i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem a hi) z

theorem cross_zero (z : I → ℂ) (a : I → ℚ) :
    crossSum z a 0 = ((∑ l ∈ univ.image a, Complex.normSq (circleBlock z a l) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  simp only [← Complex.mul_conj]
  unfold crossSum
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image a)
    (g := a) (fun i hi => mem_image_of_mem _ hi)]
  refine sum_congr rfl fun l _ => ?_
  unfold circleBlock
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_sum,Finset.mul_sum,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_eq_zero,(mem_filter.mp hi).2,eq_comm (a := l) (b := a j)]

theorem cross_top (z : I → ℂ) (a : I → ℚ) {m M : ℚ}
    (hm : ∀ i, m ≤ a i) (hM : ∀ i, a i ≤ M) :
    crossSum z a (M-m) = circleBlock z a M * conj (circleBlock z a m) := by
  unfold crossSum circleBlock
  rw [Finset.sum_mul,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : a i = M
  · rw [ite_eq_left hi,map_sum,Finset.mul_sum,sum_filter]
    simp [hi]
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun j _ => ite_eq_right (by linarith [lt_of_le_of_ne (hM i) hi,hm j])

theorem residual_zero {s : Finset ℚ} {m M : ℚ} (hm : m ∈ s) (hM : M ∈ s)
    (hne : m ≠ M) (q : ℚ → ℝ) (hq : ∀ i ∈ s, 0 < q i)
    {n : ℝ} (h : ∑ i ∈ s, q i = n+n) (hp : q M * q m = n*n) :
    q m = n ∧ ∀ i ∈ s, i = m ∨ i = M := by
  have hm' : m ∈ s.erase M := mem_erase.mpr ⟨hne,hm⟩
  rw [← sum_erase_add _ _ hM,← sum_erase_add _ _ hm'] at h
  have hsum : 0 ≤ ∑ i ∈ (s.erase M).erase m, q i :=
    sum_nonneg fun i hi => (hq i (mem_of_mem_erase (mem_of_mem_erase hi))).le
  have hle : q m + q M ≤ n+n := by linarith
  have he : q m = q M := by
    have h₁ := mul_self_le_mul_self (add_nonneg (hq m hm).le (hq M hM).le) hle
    nlinarith [sq_nonneg (q m - q M)]
  have hq' : q m = n := by nlinarith [hq m hm]
  refine ⟨hq',fun i hi => ?_⟩
  by_contra! hh
  have ht : i ∈ (s.erase M).erase m :=
    mem_erase.mpr ⟨hh.1,mem_erase.mpr ⟨hh.2,hi⟩⟩
  have hg := single_le_sum (f := q)
    (fun j hj => (hq j (mem_of_mem_erase (mem_of_mem_erase hj))).le) ht
  linarith [hq i hi]

namespace Obs
variable (w : Obs R)

theorem block_nonzero {a : Fin r → ℚ} {l : ℚ} (h : l ∈ univ.image a) :
    circleBlock (plane ∘ w.z) a l ≠ 0 := by
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  exact w.tail_nonzero _ ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

theorem plane_normSq {x : Freq} {n : ℕ} (h : radius x = n) :
    Complex.normSq (plane x) = n := by
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj,plane_norm,h,Int.cast_natCast,Complex.ofReal_natCast]

theorem impossible_blocks (a : Fin r → ℚ) {m M : ℚ}
    (hm : m ∈ univ.image a) (hM : M ∈ univ.image a) (hne : m ≠ M)
    (hc : crossSum (plane ∘ w.z) a 0 = (w.P.n : ℂ) + w.P.n)
    (hp : circleBlock (plane ∘ w.z) a M * conj (circleBlock (plane ∘ w.z) a m) =
      plane w.x * conj (plane w.y)) : False := by
  let B := circleBlock (plane ∘ w.z) a
  have hc' : ∑ i ∈ univ.image a, Complex.normSq (B i) = (w.P.n : ℝ) + w.P.n := by
    rw [cross_zero] at hc
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_add,Complex.ofReal_natCast] using hc
  have hp' := congrArg Complex.normSq hp
  simp only [Complex.normSq_mul,Complex.normSq_conj,plane_normSq w.hx,plane_normSq w.hy] at hp'
  obtain ⟨hb,hs⟩ := residual_zero hm hM hne (fun i => Complex.normSq (B i))
    (fun _ hi => Complex.normSq_pos.mpr (w.block_nonzero hi)) hc' hp'
  have ht : univ.image a = {m,M} := by
    ext i
    rw [mem_insert,mem_singleton]
    exact ⟨hs i,by rintro (rfl|rfl) <;> assumption⟩
  have hz := sum_blocks (plane ∘ w.z) a
  rw [ht,sum_pair hne] at hz
  have hx : plane w.x + plane w.y + (B m + B M) = 0 := by
    have hh := congrArg plane w.valid.sum
    rw [map_zero,map_add,map_add,map_sum] at hh
    rw [show B m + B M = _ from hz]
    exact hh
  have hq : B m * conj (B m) = plane w.y * conj (plane w.y) := by
    rw [Complex.mul_conj,Complex.mul_conj,hb,plane_normSq w.hy]
  have hmx : B M * plane w.y = plane w.x * B m := by
    apply mul_right_cancel₀ (show conj (B m) ≠ 0 from
      (map_ne_zero (starRingEnd ℂ)).mpr (w.block_nonzero hm))
    change B M * conj (B m) = _ at hp
    linear_combination plane w.y * hp - plane w.x * hq
  have hxy : plane w.x + plane w.y ≠ 0 := by
    rw [← map_add]
    exact (map_ne_zero_iff _ plane_injective).mpr w.pair_ne
  apply w.tail_not_x (univ.filter fun i => a i = M)
  change plane w.x + B M = 0
  apply mul_left_cancel₀ hxy
  rw [mul_zero]
  linear_combination plane w.x * hx + hmx

end Obs
end Bourgain
