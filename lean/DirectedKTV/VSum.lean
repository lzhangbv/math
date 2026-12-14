import DirectedKTV.VPotential

/-! Comparison at zero length and summation over a list with possible
repetitions. Each charged item has a witness in the list, and its witness
determines the item uniquely. -/
noncomputable section
namespace Q8.Rev
open Finset DirectedMix
open scoped Classical
variable {S : Type} [Fintype S]

theorem transfer_nn (X Y : S) (a : S → S → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (L : ℝ) (hl : 0 ≤ L)
    (test : ∀ g : S → ℝ, (∀ x y, 0 < a x y → |g x - g y| ≤ (a x y)⁻¹) →
      g X - g Y ≤ L) (f : S → ℝ) :
    diff f X Y ≤ L * ∑ x, ∑ y, a x y * diff f x y := by
  let E := ∑ x, ∑ y, a x y * diff f x y
  have nn : 0 ≤ E := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (ha _ _) (sq_nonneg _)
  change diff f X Y ≤ L * E
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / (E+1)
  have hp : 0 < δ := by unfold δ; positivity
  apply (transfer_abs X Y a ha (L+δ) (by positivity)
    (fun g h => (test g h).trans (le_add_of_nonneg_right hp.le)) f).trans
  change (L+δ)*E ≤ L*E+ε
  have hd : δ * (E+1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith only [hd,hp]

private theorem sum_list_nn {β : Type} {B : List β} {g : β → ℝ}
    (nn : ∀ b ∈ B, 0 ≤ g b) :
    ∑ b ∈ B.toFinset, g b ≤ (B.map g).sum := by
  induction B with
  | nil => simp
  | cons b l ih =>
    have h := ih fun a ha => nn a (List.mem_cons_of_mem b ha)
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases hb : b ∈ l.toFinset
    · rw [insert_eq_of_mem hb]
      exact h.trans (le_add_of_nonneg_left (nn b (by simp)))
    rw [sum_insert hb]
    exact add_le_add le_rfl h

theorem sum_into_list {α β : Type} {A : Finset α} {B : List β} {f : α → ℝ} {g : β → ℝ}
    (R : α → β → Prop) (nn : ∀ b ∈ B, 0 ≤ g b)
    (h : ∀ a ∈ A, ∃ b ∈ B, R a b ∧ f a ≤ g b)
    (uniq : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, R a b → R a' b → a = a') :
    ∑ a ∈ A, f a ≤ (B.map g).sum := by
  apply le_trans _ (sum_list_nn nn)
  apply le_trans (b:=∑ a ∈ A, ∑ b ∈ B.toFinset, if R a b then g b else 0)
  · apply sum_le_sum
    intro a ha
    obtain ⟨b,hb,hab,le⟩ := h a ha
    apply le.trans
    apply le_trans _ (single_le_sum (f:=fun b => if R a b then g b else 0)
      (fun x hx => ite_nonneg (nn x (List.mem_toFinset.mp hx)) le_rfl)
      (List.mem_toFinset.mpr hb))
    simp [hab]
  rw [sum_comm]
  apply sum_le_sum
  intro b hb
  have hb' := List.mem_toFinset.mp hb
  by_cases e : ∃ a ∈ A, R a b
  · obtain ⟨a,ha,hab⟩ := e
    rw [sum_eq_single_of_mem a ha,ite_eq_left hab]
    intro a' ha' ne
    exact ite_eq_right fun h' => ne (uniq a' ha' a ha b hb' h' hab)
  push Not at e
  rw [sum_eq_zero fun a ha => ite_eq_right (e a ha)]
  exact nn b hb'
end Q8.Rev
