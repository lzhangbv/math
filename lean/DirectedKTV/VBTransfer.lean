import DirectedKTV.VBMoves
import DirectedKTV.VRCircuit

/-! Theorem 2.1 on actual rectangular tables with any missing matching,
including unequal shores and inactive vertices. -/
noncomputable section
namespace Q8.Matching
open Repair Kernel Rev DirectedMix Finset
open scoped Classical

section Transport
variable {S T : Type} [Fintype S] [Fintype T] (e : S ≃ T) (f : T → ℝ)

theorem transfer_mean : mean (f ∘ e) = mean f := by
  unfold mean
  simp only [Fintype.card_congr e,Function.comp_apply,e.sum_comp f]

theorem transfer_variance : variance (f ∘ e) = variance f := by
  unfold variance
  rw [Fintype.card_congr e,transfer_mean]
  exact congrArg (· / (Fintype.card T:ℝ)) (e.sum_comp (fun t => (f t - mean f)^2))

theorem transfer_energy (A : S → S → Prop) (B : T → T → Prop)
    (h : ∀ x y, A x y ↔ B (e x) (e y)) :
    dirichlet A (f ∘ e) = dirichlet B f := by
  unfold dirichlet
  rw [Fintype.card_congr e]
  congr 1
  trans ∑ x : S, ∑ y : T, if B (e x) y then diff f (e x) y else 0
  · apply sum_congr rfl
    intro x _
    simp only [h]
    exact e.sum_comp (fun y => if B (e x) y then diff f (e x) y else 0)
  exact e.sum_comp (fun x => ∑ y : T, if B x y then diff f x y else 0)
end Transport

variable {a b : ℕ} {M : Matching a b} {r : Margin a} {c : Margin b}

theorem comparison (f : M.Fiber r c → ℝ) :
    variance f ≤ 40000*(max a b : ℝ)^5 * dirichlet A4 f +
      192*(max a b : ℝ)^3 * dirichlet A6 f := by
  let e := M.equiv r c
  have cmp : Comparison (max a b) (pad (rowLabel b) r) (pad M.colLabel c) :=
    walsh_comparison (row_le r) (M.col_le c)
  have h := cmp.normalized (f ∘ e)
  rw [transfer_variance,transfer_energy e f _ A4 four_iff,transfer_energy e f _ A6 six_iff] at h
  simpa using h

end Q8.Matching
