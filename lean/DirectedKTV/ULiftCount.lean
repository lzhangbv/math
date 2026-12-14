import DirectedKTV.ULiftBase

/-! One common corrected color at each undirected incidence leaves at
most one product of local factorials in a record class. -/
noncomputable section
namespace Undir.Lift
open Q8.Repair Q8.Incidence Q8.Orbit DirectedMix DirectedMix.Pairing Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}

theorem fixed_record_bound (S : Finset (Index d)) (B color : Table n)
    (he : ∀ i ∈ S, H (full i).fst = B)
    (hc : ∀ i ∈ S, ∀ v j, B v j = true → color v (atCell (full i) (.inl v) j) ≠ color v j)
    (hd : ∀ i ∈ S, ∀ j ∈ S, atCell (full i) = atCell (full j) → i = j) :
    ∑ i ∈ S, wt i ≤ 1 := by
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
  let flip := fun v (_j : D₀ v) => false
  have hf : ∀ t v j, flip v (p t v j) ≠ flip v j ↔ b v (p t v j) = b v j :=
    fun t v j => iff_of_false (not_not.mpr rfl) (hc _ t.property v j j.property)
  have bound : S.card ≤ F D₀ := by
    rw [← Fintype.card_coe]
    exact DirectedMix.Pairing.fixed_record_bound D₀ b flip p hi hf inj
  have hh (t) (ht : t ∈ S) : den t = F D₀ := by
    change F (fun v => D (H (full t).fst) (.inl v)) = _
    rw [he _ ht]
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    have pos : (0:ℝ) < F D₀ := by rw [← hh z hz]; exact_mod_cast den_pos z
    calc
      _ = ∑ _i ∈ S, 1 / (F D₀:ℝ) := sum_congr rfl fun t ht => by rw [wt,hh t ht]
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ pos,one_mul]
        exact_mod_cast bound
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    norm_num

end Undir.Lift
