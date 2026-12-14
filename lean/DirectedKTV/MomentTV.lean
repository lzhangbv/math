import DirectedKTV.MomentBase

/-! A second-moment lower bound for total variation from the uniform law. -/
noncomputable section
namespace Q8.Cube
open Finset DirectedMix
variable {S : Type} [Fintype S] [DecidableEq S]

theorem eigen_moment (K : Chain S) (z : S) (f : S → ℝ) (a : ℝ)
    (he : ∀ x, step K f x = a * f x) (t : ℕ) :
    (∑ x, law K z t x * f x) = a^t * f z := by
  induction t with
  | zero => simp [law]
  | succ t ih =>
    calc
      _ = ∑ y, law K z t y * step K f y := by
        simp only [law, step, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        apply sum_congr rfl
        intro x _
        rw [K.symm y x]; ring
      _ = a * (∑ y, law K z t y * f y) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [he]; ring
      _ = _ := by rw [ih,pow_succ]; ring

omit [DecidableEq S] in
theorem eigen_uniform (K : Chain S) (f : S → ℝ) (a : ℝ)
    (he : ∀ x, step K f x = a * f x) (ha : a ≠ 1) : (∑ x, f x) = 0 := by
  have hu := step_sum K f
  simp_rw [he] at hu
  rw [← mul_sum] at hu
  have hv : (a-1) * (∑ x, f x) = 0 := by rw [sub_mul,hu]; ring
  exact (mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr ha)

private theorem overlap (u v w m : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    m^2 * (u+v-|u-v|) ≤ 4 * (u * (w-m)^2 + v * w^2) := by
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [mul_nonneg hu (sq_nonneg (2*w-m)),mul_le_mul_of_nonneg_right h (sq_nonneg w)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [mul_nonneg hv (sq_nonneg (2*w-m)),mul_le_mul_of_nonneg_right h (sq_nonneg (w-m))]

private theorem law_nn (K : Chain S) (z : S) (t : ℕ) (x : S) : 0 ≤ law K z t x := by
  induction t generalizing x with
  | zero => simp only [law]; split <;> norm_num
  | succ t ih =>
    rw [law,step]
    exact sum_nonneg fun y _ => mul_nonneg (K.nn x y) (ih y)

theorem second_tv (K : Chain S) (z : S) (t : ℕ) (f : S → ℝ) (m b : ℝ)
    (hvar : (∑ x, law K z t x * (f x - m)^2) ≤ b)
    (huni : (∑ x, f x ^ 2) = (Fintype.card S:ℝ) * b)
    (hm : 16 * b ≤ m^2) (hb : 0 < b) : 1/4 < tv K z t := by
  let u := 1 / (Fintype.card S:ℝ)
  have hne : Nonempty S := ⟨z⟩
  have hc : (Fintype.card S:ℝ) ≠ 0 := by positivity
  have un : (∑ _ : S, u) = 1 := by simp [u,hc]
  have um : (∑ x, u * (f x)^2) = b := by
    rw [← mul_sum,huni]
    unfold u
    field_simp
  have h := sum_le_sum (s:=univ) (fun x _ =>
    overlap (law K z t x) u (f x) m (law_nn K z t x) (by unfold u; positivity))
  rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,un,law_sum,um] at h
  by_contra! htv
  change (∑ x, |law K z t x - u|) / 2 ≤ _ at htv
  have hmed : 3/2 ≤ (1:ℝ)+1 - ∑ x, |law K z t x - u| := by linarith
  linarith [mul_le_mul_of_nonneg_left hmed (sq_nonneg m)]
end Q8.Cube
