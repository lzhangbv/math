import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic

/-! Differentiating the normalized circle equation over a field extension. -/
noncomputable section
open OAI.NumberTheory.Vojta.Geometry
namespace Bourgain
variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
variable {ι : Type*} [Fintype ι]

theorem dlog_sum (z : ι → K) :
    dlog k (∑ i, z i) = (∑ i, z i)⁻¹ • ∑ i, z i • dlog k (z i) := by
  simp_rw [self_smul_dlog]
  rw [dlog, map_sum]

/-- The two free summands only contribute through their ratio r.
The hypothesis is the equation UU' = (1+r)(1+1/r) in the paper. -/
theorem dlog_circle (z : ι → K) (r : K)
    (hu : ∑ i, z i ≠ 0) (hv : ∑ i, (z i)⁻¹ ≠ 0)
    (heq : (∑ i, z i) * (∑ i, (z i)⁻¹) = (1+r) * (1+r⁻¹)) :
    (∑ i, z i)⁻¹ • (∑ i, z i • dlog k (z i)) -
    (∑ i, (z i)⁻¹)⁻¹ • (∑ i, (z i)⁻¹ • dlog k (z i)) =
    dlog k (1+r) + dlog k (1+r⁻¹) := by
  have h : (1+r) * (1+r⁻¹) ≠ 0 := heq ▸ mul_ne_zero hu hv
  rw [← dlog_mul k (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), ← heq,
    dlog_mul k hu hv, dlog_sum k z, dlog_sum k (fun i => (z i)⁻¹)]
  simp only [dlog_inv, smul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

end Bourgain
