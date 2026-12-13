import Bourgain.Kernel

noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {n k m : ℕ} {a : Circle n → ℝ}

def Wide (c H : ℝ) (x : Fin m → Circle n) :=
  ∃ i j, c*H ≤ circleDistance (point (x i)) (point (x j))

theorem unit_wide (hn : 0 < n) (hm : 3 ≤ m) (x : Fin m → Circle n)
    (hd : Nondegenerate (point ∘ x)) {c : ℝ} (hc : c ≤ Real.log 2 / 2) : Wide c 1 x := by
  let i : Fin m := ⟨0,by omega⟩
  have hr (j) : radius (point (x j)) = n := (x j).property
  let f := realCoord (point (x i))
  have he : f (point (x i)) = n := by
    rw [← hr i]; simp [f,realCoord,radius,sq]
  have hs : ∑ j, f (point (x j)) = 0 := by
    rw [← map_sum,show ∑ j, point (x j) = 0 from hd.1,map_zero]
  obtain ⟨j,hj⟩ : ∃ j, f (point (x j)) < 0 := by
    by_contra! hh
    have h := single_le_sum (f := fun j => f (point (x j))) (fun j _ => hh j) (mem_univ i)
    rw [he,hs] at h
    omega
  have hij : i ≠ j := by rintro rfl; omega
  have ht : point (x i) + point (x j) ≠ 0 := by
    have hne : ({i,j} : Finset (Fin m)) ≠ univ := by
      intro e
      have h := congrArg Finset.card e
      rw [card_pair hij,card_univ,Fintype.card_fin] at h
      omega
    simpa [hij] using hd.2 {i,j} (by simp) hne
  have hv := radius_pos ht
  have hid : radius (point (x i) + point (x j)) =
      radius (point (x i)) + radius (point (x j)) + 2*f (point (x j)) := by
    simp only [radius,Pi.add_apply,f,realCoord,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    ring
  rw [hid,hr,hr] at hv
  have hD : 2 ≤ denominator (point (x j)) (point (x i)) := by
    by_contra! hh
    have hp := denominator_pos hn (hr i) (point (x j))
    have hh' := ((denominator_dvd hn (hr i) (point (x j)) 1).mp (by
      rw [show denominator (point (x j)) (point (x i)) = 1 by omega])).1
    rw [Nat.cast_one,one_mul] at hh'
    have hn' := Int.le_of_dvd (neg_pos.mpr hj) (dvd_neg.mpr hh')
    omega
  refine ⟨j,i,?_⟩
  rw [mul_one]
  exact hc.trans (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num)
    (by exact_mod_cast hD)) (by norm_num))

open Gauss
theorem kernel_avg (_hn : 0 < n) (ha : a ∈ evenUnit n) {H α : ℝ} (hh : 0 < H)
    (ho : ∀ o : Circle n, α ≤ outsideMass a (point o) (H/2)) :
    avgSquare a (kernel H) ≤ 1 - α / 2 := by
  have hb (x y : Circle n) : kernel H y x ≤ 1 - outsideBit (point x) (H/2) y / 2 := by
    unfold kernel outsideBit
    split
    · rename_i h
      have ht := Real.exp_le_exp.mpr (show -(2 * circleDistance (point y) (point x))/H ≤ -1 from
        (div_le_iff₀ hh).mpr (by linarith))
      rw [Real.exp_neg] at ht
      exact ht.trans (by
        have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
          (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1])
        rw [one_div] at h1
        linarith)
    · have hd := log_nat_nonneg (denominator (point y) (point x))
      rw [zero_div,sub_zero]
      exact Real.exp_le_one_iff.mpr ((div_nonpos_of_nonpos_of_nonneg
        (by unfold circleDistance;linarith) hh.le))
  unfold avgSquare
  rw [sum_comm]
  calc
    _ ≤ ∑ x, a x ^ 2 * (1 - α / 2) := by
      refine sum_le_sum fun x _ => ?_
      calc
        _ ≤ ∑ y, a y^2 * a x^2 * (1 - outsideBit (point x) (H/2) y / 2) :=
          sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb x y) (by positivity)
        _ = a x ^ 2 * (1 - outsideMass a (point x) (H/2) / 2) := by
          simp only [outsideMass,rowMass,mul_sub,mul_one,← mul_div_assoc,
            mul_right_comm _ (a x ^ 2),sum_sub_distrib,← sum_div,← sum_mul,ha.2.2]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ho x]) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,ha.2.2,one_mul]

theorem spread (hk : 3 ≤ k) (hn : 0 < n) (ha : Extremal k a) (hp : 0 < energy k point a)
    {H α c : ℝ} (hh : 0 < H) (hα : 0 < α) (hc0 : 0 ≤ c) (hc : c ≤ α/16)
    (ho : ∀ o : Circle n, α ≤ outsideMass a (point o) (H/2)) :
    α / 8 ≤ ∑ x, (momentLaw k ha.1 hp).p x * (if Wide c H x.val then 1 else 0) := by
  let P := momentLaw k ha.1 hp
  let M := ((k+k : ℕ) : ℝ)
  have hm : 4 ≤ M := by unfold M; exact_mod_cast (show 4 ≤ k+k by omega)
  have hk' := kernel_block hn (by omega) ha hp hh (fun _ => 1) (fun _ => rfl) (fun _ => by simp)
  have he : mask (fun _ : Circle n => 1) (kernel H) = kernel H :=
    funext fun x => funext fun y => by simp [mask]
  have hv : (fun x : Circle n => kernel H x x) = fun _ => 1 := by
    funext x
    rw [kernel,← distance_sum hn]; simp [tests]
  rw [he,defect] at hk'
  simp only [show ∀ x : Circle n, kernel H x x = 1 from fun x => congrFun hv x,rowMass,mul_one,ha.1.2.2] at hk'
  have hu : ∑ x, P.p x * squareSum x.val (kernel H) ≤ 2*M + M*(M-2)*(1-α/2) :=
    (sub_nonpos.mp hk').trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (kernel_avg hn ha.1 hh ho) (by unfold M at *;exact mul_nonneg (by linarith) (by linarith))))
  let W (x : ↥(support (k+k) a)) : ℝ := if Wide c H x.val then 1 else 0
  have hl (x : ↥(support (k+k) a)) :
      M^2 * ((1-2*c) - W x) ≤ squareSum x.val (kernel H) := by
    have h (i j) : 1-2*c-W x ≤ kernel H (x.val i) (x.val j) := by
      unfold W kernel
      split
      · rename_i hw
        linarith [Real.exp_pos (-(2*circleDistance (point (x.val i)) (point (x.val j)))/H)]
      · rename_i hw
        have hlt := lt_of_not_ge (fun h => hw ⟨i,j,h⟩)
        apply le_trans _ (Real.add_one_le_exp _)
        have hv' := (le_div_iff₀ hh).mpr
          (show -2*c*H ≤ -(2*circleDistance (point (x.val i)) (point (x.val j))) by linarith)
        linarith
    have hx := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => h i j))
    simpa only [squareSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,sq,M] using hx
  have hs := (sum_le_sum (s := univ) (fun x _ => mul_le_mul_of_nonneg_left (hl x) (P.pos x).le)).trans hu
  have he' : (∑ x, P.p x * (M^2*((1-2*c)-W x))) = M^2 * ((1-2*c) - ∑ x, P.p x * W x) := by
    simp only [mul_left_comm (P.p _) (M^2),← mul_sum,mul_sub,sum_sub_distrib,← sum_mul,P.total,one_mul]
  rw [he'] at hs
  apply le_of_mul_le_mul_left _ (show 0 < M^2 by exact sq_pos_of_pos (by linarith))
  change _ ≤ M^2 * ∑ x, P.p x * W x
  linarith [mul_le_mul_of_nonneg_left hc (sq_nonneg M),
    mul_nonneg (mul_nonneg (show 0 ≤ M by linarith) (show 0 ≤ M-4 by linarith)) hα.le]

end Bourgain
