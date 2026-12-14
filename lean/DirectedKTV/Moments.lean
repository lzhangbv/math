import DirectedKTV.MomentEigen
import DirectedKTV.MomentTV

/-! The all-positive corner remains far from stationarity up to an explicit
multiple of (log k)/p steps when every coordinate flips with probability p.
No estimate on the number of possible steps or trajectories is used. -/
noncomputable section
namespace Q8.Cube
open Finset DirectedMix
variable {k : ℕ} {S : Type} [Fintype S] [DecidableEq S]

theorem signal {p : ℝ} (hk : 0 < k) (hp : 0 < p) (hu : 4*p ≤ 1) (t : ℕ)
    (ht : 8*p*(t:ℝ) ≤ Real.log k - Real.log 16) :
    16 * (k:ℝ) ≤ ((1-2*p)^t * (k:ℝ))^2 := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hq : 0 < 1-2*p := by linarith
  have hi : (1-2*p)⁻¹ ≤ 1+4*p := by
    rw [inv_le_iff_one_le_mul₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left hu hp.le]
  have hl : - (4*p) ≤ Real.log (1-2*p) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by norm_num) hk'.ne',
    Real.log_pow,Real.log_mul (by positivity) hk'.ne',Real.log_pow]
  norm_num
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

theorem slow (K : Chain S) (e : (Fin k → Bool) ≃ S) (hk : 0 < k) {p : ℝ}
    (hp : 0 < p) (hu : 4*p ≤ 1)
    (flip : ∀ x i, K.P (e x) (e (toggle i x)) = p)
    (rest : ∀ x y, y ≠ x → (∀ i, y ≠ toggle i x) → K.P (e x) (e y) = 0)
    (t : ℕ) (ht : 8*p*(t:ℝ) ≤ Real.log k - Real.log 16) :
    1/4 < tv K (e (fun _ => false)) t := by
  let z := e (fun _ => false)
  let m := (1-2*p)^t * (k:ℝ)
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h1 : (∑ x, law K z t x * mag e x) = m := by
    rw [eigen_moment K z (mag e) _ (step_mag K e flip rest)]
    unfold z m
    rw [mag_pos_corner]
  have he := step_mag_sq K e flip rest
  have h2 := eigen_moment K z _ _ he t
  have hz : mag e z = (k:ℝ) := mag_pos_corner e
  simp only [hz,mul_sub,sum_sub_distrib,← sum_mul,law_sum,one_mul] at h2
  have h3 := eigen_uniform K _ _ he (by linarith)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_eq_zero] at h3
  have h4 : (1-4*p)^t * ((k:ℝ)^2 - k) ≤ m^2 := by
    unfold m
    rw [mul_pow,pow_right_comm (1-2*p)]
    have hl : 0 ≤ 1-4*p := by linarith
    have hr : 1-4*p ≤ (1-2*p)^2 := by nlinarith [sq_nonneg p]
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ hk'.le) (pow_nonneg hl t)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hr t) (sq_nonneg _))
  apply second_tv K z t (mag e) m k _ h3 (signal hk hp hu t ht) hk'
  have expand (x : S) :
      law K z t x * (mag e x - m)^2 =
      law K z t x * mag e x ^ 2 - 2*m * (law K z t x * mag e x) + m^2 * law K z t x := by
    ring
  simp_rw [expand]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h1,law_sum]
  linarith
end Q8.Cube
