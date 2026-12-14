import DirectedKTV.FCount
import DirectedKTV.UPrice

/-! One common corrected color at each undirected incidence leaves at
most one product of local factorials in a record class. -/
noncomputable section
namespace Undir.Weighted
open Undir.Lift
open Q8.Weighted (mult deg Pins)
open Q8.Sharp (Box)
open Q8.Repair Q8.Incidence Q8.Orbit DirectedMix DirectedMix.Pairing Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}

set_option maxRecDepth 3500 in
theorem fixed_pair_bound (S : Finset (Lift.Index d)) (B color : Table n) (q : Box n)
    (pins : ∀ i ∈ S, Pins (full i) q)
    (he : ∀ i ∈ S, H (full i).fst = B)
    (hc : ∀ i ∈ S, ∀ v j, B v j = true → color v (atCell (full i) (.inl v) j) ≠ color v j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, atCell (full i) = atCell (full j) → i = j) :
    ∑ i ∈ S, wt i * mult (full i) q ≤ 2 := by
  let D₀ := fun v => D B (.inl v)
  have hm (t : ↥S) (v : Fin n) (j : D₀ v) :
      bit B (.inl v) (atCell (full t.val) (.inl v) j) = true := by
    have h : bit (H (full t.val).fst) (.inl v) j.val = true := by
      rw [he _ t.property]; exact j.property
    exact (congrArg (fun X => bit X (.inl v) (atCell (full t.val) (.inl v) j))
      (he _ t.property).symm).trans (atCell_mem _ _ _ h)
  let p : ↥S → ∀ v, D₀ v → D₀ v := fun t v j => ⟨atCell (full t.val) (.inl v) j,hm t v j⟩
  have hi : ∀ t v, Function.Involutive (p t v) :=
    fun t v j => Subtype.ext (atCell_inv (full t.val) (.inl v) j)
  have inj : Function.Injective p := by
    intro t u hp
    apply Subtype.ext
    apply hd _ t.property _ u.property
    have eq (v j : Fin n) :
        atCell (full t.val) (.inl v) j = atCell (full u.val) (.inl v) j := by
      by_cases hj : bit B (.inl v) j = true
      · exact congrArg Subtype.val (congrFun (congrFun hp v) ⟨j,hj⟩)
      · have ht : bit (H (full t.val).fst) (.inl v) j ≠ true := by
          rw [he _ t.property]; exact hj
        have hu : bit (H (full u.val).fst) (.inl v) j ≠ true := by
          rw [he _ u.property]; exact hj
        simp only [atCell,dite_eq_right ht,dite_eq_right hu]
    funext w j
    cases w with
    | inl v => exact eq v j
    | inr v => rw [← coherent,← coherent,eq]
  let b := fun v (j : D₀ v) => color v j
  have sizes (t) (ht : t ∈ S) : den t = F D₀ := by
    change F (fun v => D (H (full t).fst) (.inl v)) = _
    rw [he _ ht]
  have opp : ∀ t v j, b v (p t v j) ≠ b v j :=
    fun t v j => hc _ t.property v j j.property
  by_cases h : S.Nonempty
  · obtain ⟨t₀,ht₀⟩ := h
    let v := q.1 0
    let w := q.1 1
    let s : ↥S := ⟨t₀,ht₀⟩
    let i : D₀ v := ⟨q.2 0,by rw [← he _ s.property]; exact (pins t₀ ht₀).ha⟩
    let x : D₀ w := ⟨q.2 2,by rw [← he _ s.property]; exact (pins t₀ ht₀).hb⟩
    have f (t : ↥S) : p t v i = p s v i :=
      Subtype.ext ((pins t.val t.property).first.trans (pins t₀ ht₀).first.symm)
    have g (t : ↥S) : p t w x = p s w x :=
      Subtype.ext ((pins t.val t.property).second.trans (pins t₀ ht₀).second.symm)
    let forget (u : Sigma D₀) := (u.fst,u.snd.val)
    have hx : (⟨v,i⟩ : Sigma D₀) ≠ ⟨w,x⟩ :=
      fun e => (pins t₀ ht₀).sep (congrArg forget e)
    have hy : (⟨v,i⟩ : Sigma D₀) ≠ ⟨w,p s w x⟩ := by
      intro e
      apply (pins t₀ ht₀).sep'
      rw [← (pins t₀ ht₀).second]
      exact congrArg forget e
    have count := two_fixed_bound D₀ b p hi opp inj v w i (p s v i) x (p s w x) f g hx hy
    rw [Fintype.card_coe] at count
    have pos : (0:ℝ) < F D₀ := by rw [← sizes t₀ ht₀]; exact_mod_cast den_pos t₀
    let a := Fintype.card (D₀ v)/2
    let z := Fintype.card (D₀ w)/2
    calc
      _ = ∑ _t ∈ S, (a:ℝ) * (z:ℝ) / (F D₀:ℝ) := by
        apply sum_congr rfl
        intro t ht
        unfold wt mult deg
        rw [sizes t ht,he t ht,div_mul_eq_mul_div,one_mul]
      _ ≤ 2 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,div_le_iff₀ pos]
        exact_mod_cast count
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    norm_num

theorem pinned_load (T : Finset (Lift.Index d)) (b : Box n) (R L : Table n) (red : Bool)
    (hv : ∀ t ∈ T, Record.Valid t b R L red ∧ Pins (full t) b) :
    ∑ t ∈ T, wt t * mult (full t) b ≤ 2 := by
  apply fixed_pair_bound T (Q8.Incidence.delta R L) (Record.colour b R) b
    (fun t h => (hv t h).2) (fun t h => (hv t h).1.support) _
    (fun t ht s hs => Record.recover (hv t ht).1 (hv s hs).1)
  intro t ht v j hj
  rw [← (hv _ ht).1.support] at hj
  exact (hv _ ht).1.opp v j hj

end Undir.Weighted
