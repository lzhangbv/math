import Bourgain.RowModel

/-! The finite-cover-to-moment argument with the normalized rows as input.
There is no analytic operator assumption on the selection in this module. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {k n : ℕ} {R : Regime (2*k-2)} {θ B Ksel Kmass : ℝ}

def Selection.HasRows {r : ℕ} {R : Regime r} (S : Selection R θ B Ksel Kmass)
    (n : ℕ) : Prop :=
  ∀ e ∈ univ \ S.high, ∀ y, ∀ J ⊆ Law.atom S.d (univ.erase e) y,
    J.Nonempty → Nonempty (RowModel n (S.slice e y) S.u S.w J)

theorem Selection.single_of_rows (S : Selection R θ B Ksel Kmass) (rows : S.HasRows n)
    (hk : 3 ≤ k) (hn : 0 < n) {a : Circle n → ℝ} (ha : Extremal k a)
    (he : energy k point a = B^(2*k)) {l : ℕ} (hl : 0 < l) (hlk : 2*l ≤ k)
    {τ : ℝ} (ht : 0 < θ) (hu : 0 ≤ τ)
    (hpow : 2*θ + ((2*l : ℕ) : ℝ)*τ = 1)
    (hsum : θ + τ + ((2*k-3 : ℕ) : ℝ) * ((2*k : ℕ) : ℝ)⁻¹ = 1) : S.SingleEstimate := by
  intro e he' y d J hJ
  by_cases hj : J.Nonempty
  · obtain ⟨M⟩ := rows e he' y J hJ hj
    let _ : Nonempty ↥J := hj.to_subtype
    have hb : 0 < B := zero_lt_one.trans_le S.hB
    have hem := ha.row_moment (by omega) hn hb he (by omega : 0 < 2*l) hlk
    have ef (j : ↥J) : energy (2*l) point (M.f j) ≤ ((4*B)^2)^(2*l) := by
      rw [← pow_mul]; exact hem _ (M.nf j) (M.uf j)
    have eg (j : ↥J) : energy (2*l) point (M.g j) ≤ ((4*B)^2)^(2*l) := by
      rw [← pow_mul]; exact hem _ (M.ng j) (M.ug j)
    have eh (i : Fin (2*k-2)) : energy k point (M.h i) ≤ (4*B)^(2*k) :=
      ha.row_moment (by omega) hn hb he (by omega) le_rfl _ (M.nh i) (M.uh i)
    refine (M.dominates (fun j hj => S.admissible e he' y j (hJ hj)) d).trans ?_
    have hs := single_condition (by omega : 0 < k) hl ht.le hu hpow
      (r := 2*k-2) hsum d (point_circle hn) M.f M.g M.h M.uf M.ug M.disjoint
      M.nf M.ng (by positivity : 0 < 4*B) ef eg eh
    rw [Fintype.card_coe, show ((2*l : ℕ) : ℝ)*τ = 1-2*θ by linarith] at hs
    exact hs
  · rw [not_nonempty_iff_eq_empty.mp hj, sum_empty]
    exact mul_nonneg S.hD.le (Real.rpow_nonneg (by positivity) _)

end Bourgain
