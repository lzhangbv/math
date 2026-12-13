import Bourgain.ChartSum
noncomputable section
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith
open Filter Function Finset
open scoped Classical
namespace Bourgain.Adelic

variable {K L T : Type} [Field K] [CharZero K] [Fintype L] [DecidableEq L]
  [Fintype T] [DecidableEq T]

/-- The coordinates in L include shared parameters and every unchanged
transcendence coordinate. The T coordinates are free to switch separately. -/
def chart (z : L ⊕ T → K) (y : T → K) (a : Finset T) : L ⊕ T → K
  | .inl i => z (.inl i)
  | .inr t => if t ∈ a then y t else z (.inr t)

omit [CharZero K] [Fintype L] [DecidableEq L] [Fintype T] in
theorem chart_ne {z : L ⊕ T → K} {y : T → K} (hz : ∀ i, z i ≠ 0) (hy : ∀ t, y t ≠ 0)
    (a : Finset T) (i : L ⊕ T) : chart z y a i ≠ 0 := by
  cases i with
  | inl i => exact hz _
  | inr i => rw [chart]; split <;> first | apply hz | apply hy

/-- The logarithmic derivatives in the directions indexed by L are unrestricted.
Off the diagonal in the selected directions the derivative is zero, as it is
for independent copies of one algebraic relation. -/
theorem chart_det (b : Module.Basis (L ⊕ T) K Ω[K⁄ℚ]) (z : L ⊕ T → K)
    (hz : ∀ i, dlog ℚ (z i) = b i) (y x : T → K)
    (hy : ∀ i j, b.repr (dlog ℚ (y j)) (.inr i) = if i = j then x i else 0)
    (a : Finset T) :
    (∏ t ∈ a, x t) = b.det (fun i => dlog ℚ (chart z y a i)) := by
  let U : Matrix L T K := Matrix.of fun i j => b.repr (dlog ℚ (chart z y a (.inr j))) (.inl i)
  let D : T → K := fun t => if t ∈ a then x t else 1
  have hm : b.toMatrix (fun i => dlog ℚ (chart z y a i)) =
      Matrix.fromBlocks 1 U 0 (Matrix.diagonal D) := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [chart,hz,Matrix.one_apply,Finsupp.single_apply,eq_comm]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j => simp [chart,hz]
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply]
        by_cases he : i = j
        · subst j
          by_cases hj : i ∈ a <;> simp [chart,D,hj,hz,hy]
        · by_cases hj : j ∈ a <;> simp [chart,hj,he,hz,hy]
  rw [Module.Basis.det_apply,hm,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,
    Matrix.det_diagonal]
  simp only [D,← prod_filter,filter_mem_eq_inter,univ_inter]

end Bourgain.Adelic
