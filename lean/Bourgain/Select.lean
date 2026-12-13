import Bourgain.Parameters
import Bourgain.Ratio

/-! Apply the simultaneous threshold selection to the localized law.
The second conditioning is the only additional loss of probability. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
open Gauss Pattern

variable {r n : ℕ} {θ : ℝ} {T : Type} [Fintype T] {a : Circle n → ℝ}

def active (o : Circle n) (R : Finset (Cut n)) (z : Circle n) :=
  Law.labels (fun (_ : Unit) y => tests o y) R () z

omit [Fintype T] in
theorem paired_active (hn : 0 < n) (X : T → Fin (r+2) → Circle n)
    (hz : ∀ x, Nondegenerate (point ∘ X x)) (o : Circle n) (R : Finset (Cut n)) :
    Paired (fun i x => active o R (X x i)) := by
  intro i x b hb
  simp only [active,Law.labels,mem_inter] at hb ⊢
  obtain ⟨j,hj,ht⟩ := no_singleton hn (X x) (hz x).1 o b i hb.1
  exact ⟨j,hj,ht,hb.2⟩

namespace Parameters
variable (D : Parameters r θ)
set_option maxHeartbeats 1200000 in
theorem select (hn : 0 < n) (ha : a ∈ evenUnit n) {H V Z : ℝ}
    (hH : 1 ≤ H) (hV : 1 ≤ V) (hZ : V^(r+2)*D.δ ≤ Z)
    (o : Circle n) (X : T → Fin (r+2) → Circle n) (hin : Function.Injective X)
    (P : Law T) (hp : ∀ x, Z * P.p x = ∏ i, a (X x i))
    (hl : ∀ x, localized D.c D.C H o (X x)) :
    ∃ A : Selection D.regime θ V D.slack (-Real.log D.δ), A.HasRows n := by
  let A (i : Fin (r+2)) (x : T) := tests o (X x i)
  let K := 2 * D.C * H
  have hk (i : Fin (r+2)) (x : T) : ∑ b ∈ A i x, Real.log (pr b) ≤ K := by
    unfold A K
    rw [distance_sum hn]
    linarith [(hl x).2.2 i]
  have hh := zero_lt_one.trans_le hH
  have hu := mul_pos D.posU hh
  have he : D.penalty * ((Fintype.card (Fin (r+2)) : ℝ) * K) ≤ D.budget*H := by
    rw [Fintype.card_fin]; unfold K budget; exact le_of_eq (by ring)
  obtain ⟨R,F,hF,hscore,S,hpr,hpool⟩ := P.select_thresholds A D.penalty D.loss
    D.posP.le D.posL.le pr prime_pr hk hu he
  let Q := P.given F hF
  have hf := P.prob_pos hF
  have hv := zero_lt_one.trans_le hV
  have hd := D.hδ
  have hz := lt_of_lt_of_le (by positivity) hZ
  have hnd (x : ↥F) : Nondegenerate (point ∘ X x.val) := (hl x.val).1
  let U : Retained D.regime a (Cut n) ↥F := {
    hn := hn
    ha := ha
    H := H
    hH := hH
    o := o
    X := X ∘ Subtype.val
    inj := hin.comp Subtype.val_injective
    lab := active o R
    paired := paired_active hn (X ∘ Subtype.val) hnd o R
    P := Q
    Z := Z * P.prob F
    hZ := mul_pos hz hf
    orig := by
      intro x
      change Z * P.prob F * (P.p x.val / P.prob F) = ∏ i, a (X x.val i)
      rw [mul_assoc,mul_div_cancel₀ _ hf.ne',hp]
    nd := hnd
    wide := fun x => (hl x.val).2.1
    bound := by
      intro x i
      change circleDistance (point (X x.val i)) (point o) ≤ 2 * D.C * H / 2
      linarith [(hl x.val).2.2 i]
    sets := fun i l s => S i l (D.u s)
    prime := fun _ _ _ => hpr _ _ _
    weight := by
      intro x s
      have hb := (hpool (D.u s) (D.posu s) x.val x.property).1
      have hw := sum_le_card_nsmul univ _ _ (fun i _ => hb i)
      rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hw
      refine hw.trans ?_
      change ((r+2 : ℕ) : ℝ) * (Real.exp (D.u s)*K) ≤
        ((r+2 : ℕ) : ℝ) * (Real.exp (D.u s)*(2*D.C)) * H
      unfold K
      exact le_of_eq (by ring)
    tail := by
      intro x s
      have hb := (hpool (D.u s) (D.posu s) x.val x.property).2
      rw [D.tail_budget] at hb
      simp only [A,image_eq hn] at hb
      exact hb }
  rw [Fintype.card_fin,Law.objective] at hscore
  have hℓ := neg_nonneg.mpr (Real.log_nonpos hf.le (P.prob_le_one F))
  exact U.realize hV hℓ (D.score hscore) (D.log_bound hV hf hZ)

end Parameters
end Bourgain
