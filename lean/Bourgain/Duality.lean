import Bourgain.Restoration

/-! Positive finite-dimensional duality for the interpolation exponents in §5. -/
noncomputable section
namespace Bourgain
open Finset

def testExponent (θ : ℝ) : ℝ := (2/θ) / (2/θ - 1)

theorem testExponent_inv {θ : ℝ} (hθ : 0 < θ) :
    (testExponent θ)⁻¹ = 1 - θ/2 := by
  unfold testExponent
  rw [inv_div]
  field_simp

theorem positive_duality {Ω : Type} (s : Finset Ω) (A : Ω → ℝ) (hA : ∀ x, 0 < A x)
    {D θ : ℝ} (hD : 0 < D) (hθ : 0 < θ) (ht : θ ≤ 1)
    (h : ∀ γ : Ω → ℝ, (∀ x, 0 ≤ γ x) →
      (∑ x ∈ s, γ x * A x) ≤ D * (∑ x ∈ s, γ x ^ testExponent θ) ^ (1-θ/2)) :
    (∑ x ∈ s, (A x / D) ^ (2/θ)) ≤ 1 := by
  let γ (x : Ω) := (A x / D) ^ (2/θ - 1)
  have ha (x : Ω) : 0 < A x / D := div_pos (hA x) hD
  have hγ (x : Ω) : 0 ≤ γ x := Real.rpow_nonneg (ha x).le _
  have he (x : Ω) : γ x ^ testExponent θ = (A x / D) ^ (2/θ) := by
    have hq : 1 < 2/θ := (lt_div_iff₀ hθ).mpr (by linarith)
    unfold γ testExponent
    rw [← Real.rpow_mul (ha x).le, mul_div_cancel₀ _ (sub_pos.mpr hq).ne']
  have hf (x : Ω) : γ x * A x = D * (A x / D) ^ (2/θ) := by
    unfold γ
    rw [Real.rpow_sub_one (ha x).ne']
    field_simp
    rw [mul_div_cancel_left₀ _ (hA x).ne']
  have hh := h γ hγ
  simp_rw [he,hf,← Finset.mul_sum] at hh
  have hl := le_of_mul_le_mul_left hh hD
  by_contra! hgt
  have hr := Real.rpow_lt_rpow_of_exponent_lt hgt (show 1-θ/2 < 1 by linarith)
  rw [Real.rpow_one] at hr
  exact (not_lt.mpr hl) hr

end Bourgain
