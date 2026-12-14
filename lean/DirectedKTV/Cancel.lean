import DirectedKTV.Record

/- Cancellation in a public record class, including repeated column labels. -/
noncomputable section
namespace Q8.Coding
open Q8.Repair Q8.Kernel Q8.Incidence DirectedMix DirectedMix.Pairing Finset
variable {n : ℕ} {r c : Margin n}

theorem cancel (T : Finset (Index r c)) (a : Data r c) (U : State r c)
    (hv : ∀ t ∈ T, Valid a U t) :
    T.card ≤ F (D (delta a.Z a.L)) ∧ ∀ t ∈ T, den t = F (D (delta a.Z a.L)) := by
  let B := delta a.Z a.L
  have he (t : ↥T) : H t.val.fst = B := (hv _ t.property).support
  have hm (t : ↥T) (v : V n) (i : D B v) : bit B v (atCell t.val v i) = true := by
    have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
    exact (congrArg (fun X => bit X v (atCell t.val v i)) (he t).symm).trans
      (atCell_mem _ _ _ h)
  let p : ↥T → ∀ v, D B v → D B v := fun t v i => ⟨atCell t.val v i,hm t v i⟩
  have hi : ∀ t v, Function.Involutive (p t v) :=
    fun t v i => Subtype.ext (atCell_inv t.val v i)
  have hd : Function.Injective p := by
    intro t s hp
    apply Subtype.ext
    apply recover (hv _ t.property) (hv _ s.property)
    funext v i
    by_cases h : bit B v i = true
    · exact congrArg Subtype.val (congrFun (congrFun hp v) ⟨i,h⟩)
    · have ht : bit (H t.val.fst) v i ≠ true := by rw [he t]; exact h
      have hs : bit (H s.val.fst) v i ≠ true := by rw [he s]; exact h
      simp only [atCell,dite_eq_right ht,dite_eq_right hs]
  let b := fun v (i : D B v) => a.good v i
  let flip := fun v (_i : D B v) => false
  have hf : ∀ t v i, flip v (p t v i) ≠ flip v i ↔ b v (p t v i) = b v i := by
    intro t v i
    have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
    exact iff_of_false (not_not.mpr rfl) ((hv _ t.property).opp v i h)
  refine ⟨?_,?_⟩
  · rw [← Fintype.card_coe]
    exact fixed_record_bound (D B) b flip p hi hf hd
  · intro t ht
    unfold den
    rw [(hv _ ht).support]

abbrev Steps (r c : Margin n) := Endpts r c → Index r c → Data r c

theorem blocks (p : Index r c → ℕ → State r c) (len : Index r c → ℕ)
    (a : Steps r c)
    (hv : ∀ e t, e ∈ edges (p t) (len t) → Valid (a e t) e.1 t)
    (e : Endpts r c) (z : Code (State r c) (n^2)) :
    ∃ d : ℕ, (sameRecord p len (fun u t => encode u.1 (a u t)) e z).card ≤ d ∧
      ∀ t ∈ sameRecord p len (fun u t => encode u.1 (a u t)) e z, den t = d := by
  classical
  let T := sameRecord p len (fun u t => encode u.1 (a u t)) e z
  by_cases h : T.Nonempty
  · obtain ⟨s,hs⟩ := h
    simp only [T,sameRecord,mem_filter,mem_univ,true_and] at hs
    obtain ⟨he,hz⟩ := hs
    refine ⟨_,cancel T (a e s) e.1 ?_⟩
    intro t ht
    simp only [T,sameRecord,mem_filter,mem_univ,true_and] at ht
    obtain ⟨he',hz'⟩ := ht
    have ha := decode (hv _ _ he) (hv _ _ he') (hz.trans hz'.symm)
    rw [ha]
    exact hv _ _ he'
  · refine ⟨0,?_⟩
    change T.card ≤ 0 ∧ ∀ t ∈ T, den t = 0
    simp [not_nonempty_iff_eq_empty.mp h]
end Q8.Coding
