import Bourgain.ZeroSum

/-! Positive zero-sum masses of arbitrary (including odd) lengths. -/
noncomputable section
open MeasureTheory UnitAddTorus Finset
open scoped Classical
namespace Bourgain

variable {n : ℕ}
def indexMass (I : Type) [Fintype I] [DecidableEq I] (a : Circle n → ℝ) : ℝ :=
  ∑ x : I → Circle n, if (∑ i, point (x i)) = 0 then ∏ i, a (x i) else 0

theorem point_ne_zero (hn : 1 ≤ n) (i : Circle n) : point i ≠ 0 := by
  intro h
  have hr : radius (point i) = n := i.property
  rw [h] at hr
  simp [radius] at hr
  omega

theorem indexMass_one (I : Type) [Fintype I] [DecidableEq I] (hi : Fintype.card I = 1) (hn : 1 ≤ n)
    (a : Circle n → ℝ) : indexMass I a = 0 := by
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hi
  refine sum_eq_zero fun x _ => ?_
  rw [Fintype.sum_eq_single i (fun j h => (h (hi j)).elim), ite_eq_right (point_ne_zero hn _)]

theorem indexMass_nonneg (I : Type) [Fintype I] [DecidableEq I] {a : Circle n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    0 ≤ indexMass I a := by
  refine sum_nonneg fun x _ => ?_
  split
  · exact prod_nonneg fun _ _ => ha _
  · exact le_rfl

theorem integral_monomial (v : Freq) :
    (∫ t : Torus, mFourier v t) = if v = 0 then 1 else 0 := by
  simpa [mFourier_zero] using orthogonality v 0

theorem indexMass_eq_integral (I : Type) [Fintype I] [DecidableEq I] (a : Circle n → ℝ) :
    (indexMass I a : ℂ) =
      ∫ t : Torus, series point (fun i => (a i : ℂ)) t ^ Fintype.card I := by
  let F (x : I → Circle n) (t : Torus) :=
    (∏ i, (a (x i) : ℂ)) * mFourier (∑ i, point (x i)) t
  have he (t : Torus) :
      series point (fun i => (a i : ℂ)) t ^ Fintype.card I = ∑ x, F x t := by
    have h (x : I → Circle n) (s : Finset I) :
        mFourier (∑ i ∈ s, point (x i)) t = ∏ i ∈ s, mFourier (point (x i)) t := by
      induction s using Finset.induction_on with
      | empty => simp [mFourier_zero]
      | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, mFourier_add, ih]
    calc
      _ = ∏ _ : I, ∑ i, (a i : ℂ) * mFourier (point i) t := by simp [series]
      _ = _ := by
        rw [Fintype.prod_sum (fun (_ : I) (i : Circle n) => (a i : ℂ) * mFourier (point i) t)]
        exact sum_congr rfl fun x _ => by simp only [F, h, prod_mul_distrib]
  have hint (x : I → Circle n) : Integrable (F x) volume := by
    have hc : Continuous (F x) := continuous_const.mul (mFourier _).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [indexMass, Complex.ofReal_sum, integral_finsetSum _ (fun x _ => hint x)]
  refine sum_congr rfl fun x _ => ?_
  unfold F
  rw [integral_const_mul, integral_monomial]
  split <;> simp

theorem indexMass_le (I : Type) [Fintype I] [DecidableEq I] {j : ℕ} (hi : Fintype.card I ≤ 2*j)
    {a : Circle n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    indexMass I a ≤ 1 + energy j point a := by
  let f := series point (fun i => (a i : ℂ))
  have hcont : Continuous f := series_continuous _ _
  have hint (m : ℕ) : Integrable (fun t => ‖f t‖ ^ m) volume :=
    (hcont.norm.pow m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_even_le_energy point (fun i => (a i : ℂ)) j
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha _)] at he
  calc
    _ ≤ ‖(indexMass I a : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∫ t : Torus, ‖f t‖ ^ Fintype.card I := by
      rw [indexMass_eq_integral]
      simpa only [norm_pow] using norm_integral_le_integral_norm (fun t => f t ^ Fintype.card I)
    _ ≤ ∫ t : Torus, (1 + ‖f t‖ ^ (2*j)) := by
      apply integral_mono (hint _) ((integrable_const _).add (hint _))
      intro t
      change ‖f t‖ ^ Fintype.card I ≤ 1 + ‖f t‖ ^ (2*j)
      rcases le_total ‖f t‖ 1 with h|h
      · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h hi).trans (le_add_of_nonneg_left zero_le_one)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) (hint _), integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl he

end Bourgain
