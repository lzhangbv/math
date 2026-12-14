import DirectedKTV.UndirPairs

/-! The undirected pairing index has just one matching per vertex.
Its directed lift has two identical copies of each matching. -/
noncomputable section
namespace Undir.Lift
open Q8.Repair Q8.Incidence Q8.Orbit DirectedMix DirectedMix.Pairing Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}

abbrev Index (d : Margin n) := Sigma (fun z : Cover.Ends d => Cover.Pairs z)

def full (i : Index d) : Q8.Incidence.Index d d := Cover.idx i.snd

theorem coherent (i : Index d) (v j : Fin n) :
    atCell (full i) (.inl v) j = atCell (full i) (.inr v) j :=
  Cover.coherent i.snd v j

theorem swap_row (i : Index d) (x : Cell n) :
    (rm (full i) x).swap = cm (full i) x.swap := Cover.swap_row i.snd x

theorem swap_col (i : Index d) (x : Cell n) :
    (cm (full i) x).swap = rm (full i) x.swap := Cover.swap_col i.snd x

theorem swap_reach {i : Index d} {x y : Cell n} (h : Reach (full i) x y) :
    Reach (full i) x.swap y.swap := Cover.swap_reach (p:=i.snd) h

theorem full_injective (d : Margin n) : Function.Injective (@full n d) := by
  rintro ⟨z,p⟩ ⟨w,q⟩ h
  have hzw : z = w := by
    have h₁ := congrArg (fun t : Q8.Incidence.Index d d => t.fst.1.val) h
    have h₂ := congrArg (fun t : Q8.Incidence.Index d d => t.fst.2.val) h
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  subst w
  have hpq : p = q := by
    funext v
    apply mate_inj
    funext i
    apply Subtype.ext
    have he := congrArg (fun t : Q8.Incidence.Index d d => atCell t (.inl v) i) h
    exact ((atCell_eq (full ⟨z,p⟩) (.inl v) i).symm.trans he).trans
      (atCell_eq (full ⟨z,q⟩) (.inl v) i)
  rw [hpq]

def den (i : Index d) := F (Cover.Stars i.fst)
def wt (i : Index d) : ℝ := 1 / (den i:ℝ)

theorem multiplicity (z : Cover.Ends d) :
    (univ.filter fun t : Index d => t.fst = z).card = F (Cover.Stars z) := by
  rw [fibre_card]
  exact Cover.pairing_count z

theorem den_pos (i : Index d) : 0 < den i := by
  unfold den
  rw [← multiplicity]
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem wt_nn (i : Index d) : 0 ≤ wt i := by unfold wt; positivity
theorem wt_pos (i : Index d) : 0 < wt i := by
  have h := den_pos i
  unfold wt
  positivity

theorem demand (f : State d → ℝ) :
    ∑ i : Index d, wt i * diff f i.fst.1 i.fst.2 =
    ∑ x, ∑ y, diff f x y := by
  rw [← sum_fiberwise univ (fun i : Index d => i.fst)]
  trans ∑ z : Cover.Ends d, diff f z.1 z.2
  · apply sum_congr rfl
    intro z _
    let u : Index d := ⟨z,fun v => somePsi (Cover.liftEnds z) (.inl v)⟩
    have hp : (0:ℝ) < den u := by exact_mod_cast den_pos u
    trans ∑ _ ∈ univ.filter (fun i : Index d => i.fst = z), (1 / (den u:ℝ)) * diff f z.1 z.2
    · apply sum_congr rfl
      intro i hi
      unfold wt den
      rw [(mem_filter.mp hi).2]
    · rw [sum_const,multiplicity,nsmul_eq_mul]
      change (den u:ℝ) * _ = _
      field_simp
  · exact Fintype.sum_prod_type _

end Undir.Lift
