import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Bicolored pairings. A bad pair has equal raw bits. Toggling exactly
   one local incidence in each bad pair recovers a common bipartition
   for the entire record class, without deleting any incidence. -/
namespace DirectedMix.Pairing
open Fintype
noncomputable section
variable {I : Type}

abbrev Red (b : I → Bool) := {i : I // b i = true}
abbrev Blue (b : I → Bool) := {i : I // ¬ b i = true}
abbrev Pair (b : I → Bool) := Red b ≃ Blue b

def mate {b : I → Bool} (e : Pair b) (i : I) : I :=
  if h : b i = true then (e ⟨i,h⟩).val else (e.symm ⟨i,h⟩).val

theorem mate_inv {b : I → Bool} (e : Pair b) : Function.Involutive (mate e) := by
  intro i
  by_cases hi : b i = true
  · have h := (e ⟨i,hi⟩).property
    simp only [mate, dite_eq_left hi,dite_eq_right h]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨i,hi⟩)
  · have h := (e.symm ⟨i,hi⟩).property
    simp only [mate,dite_eq_right hi,dite_eq_left h]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)

theorem mate_opp {b : I → Bool} (e : Pair b) (i : I) : b (mate e i) ≠ b i := by
  unfold mate
  split
  next h => rw [h]; exact (e ⟨i,h⟩).property
  next h => exact fun q => h (q.symm.trans (e.symm ⟨i,h⟩).property)

theorem mate_inj {b : I → Bool} : Function.Injective (@mate I b) := by
  intro e f h
  apply Equiv.ext
  intro i
  apply Subtype.ext
  have hi := congrFun h i.val
  simpa only [mate,dite_eq_left i.property] using hi

def recode (b : I → Bool) (p : I → I) (hi : Function.Involutive p)
    (hc : ∀ i, b (p i) ≠ b i) : Pair b where
  toFun i := ⟨p i,fun h => hc i (h.trans i.property.symm)⟩
  invFun i := ⟨p i,by
    have h := hc i
    have h' := i.property
    cases hb : b i.val <;> simp_all⟩
  left_inv _ := Subtype.ext (hi _)
  right_inv _ := Subtype.ext (hi _)

theorem mate_recode (b : I → Bool) (p : I → I) (hi : Function.Involutive p)
    (hc : ∀ i, b (p i) ≠ b i) : mate (recode b p hi hc) = p := by
  funext i
  unfold mate
  split <;> rfl

theorem pair_card [Fintype I] [DecidableEq I] (b : I → Bool) (e : Pair b) :
    card (Pair b) = (card I / 2).factorial := by
  have h := card_congr (Equiv.sumCompl (fun i => b i = true))
  rw [card_sum] at h
  have eq : card (Red b) = card (Blue b) := card_congr e
  change card (Red b) + card (Blue b) = card I at h
  rw [card_equiv e,show card (Red b) = card I / 2 by omega]

def corrected (b flip : I → Bool) (i : I) := xor (b i) (flip i)

theorem opposite (b flip : I → Bool) (p : I → I)
    (hf : ∀ i, (flip (p i) ≠ flip i ↔ b (p i) = b i)) :
    ∀ i, corrected b flip (p i) ≠ corrected b flip i := by
  intro i
  have h := hf i
  unfold corrected
  revert h
  cases b (p i) <;> cases b i <;> cases flip (p i) <;> cases flip i <;> decide

variable {V : Type} [Fintype V] [DecidableEq V]
variable (D : V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
abbrev Systems (b : ∀ v, D v → Bool) := ∀ v, Pair (b v)
def F := ∏ v, (card (D v) / 2).factorial

theorem systems_card (b : ∀ v, D v → Bool) (p : Systems D b) :
    card (Systems D b) = F D := by
  rw [card_pi]
  exact Finset.prod_congr rfl fun v _ => pair_card (b v) (p v)

theorem fixed_record_bound {T : Type} [Fintype T]
    (b flip : ∀ v, D v → Bool) (p : T → ∀ v, D v → D v)
    (hi : ∀ t v, Function.Involutive (p t v))
    (hf : ∀ t v i, flip v (p t v i) ≠ flip v i ↔ b v (p t v i) = b v i)
    (hd : Function.Injective p) :
    card T ≤ F D := by
  let colors := fun v => corrected (b v) (flip v)
  let enc : T → Systems D colors := fun t v =>
    recode (colors v) (p t v) (hi t v) (opposite (b v) (flip v) (p t v) (hf t v))
  have he : Function.Injective enc := by
    intro t u h
    apply hd
    funext v
    have ht : mate (enc t v) = p t v := mate_recode _ _ _ _
    have hu : mate (enc u v) = p u v := mate_recode _ _ _ _
    rw [← ht, ← hu, h]
  by_cases h : Nonempty T
  · obtain ⟨t⟩ := h
    rw [← systems_card D colors (enc t)]
    exact card_le_of_injective enc he
  · have := not_nonempty_iff.mp h
    simp
end
end DirectedMix.Pairing
