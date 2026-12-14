import DirectedKTV.ULiftBase

/-!
# The two orientations of an undirected alternating circuit stay separate

For a directed incidence x put S(x) = swap(rowMate(x)). Two such steps
are one row mate followed by a column mate. An even sequence carrying x
to its transpose would have a diagonal midpoint, by removing one step
at each end. An odd sequence fails the color test.
-/
noncomputable section
namespace Undir.Lift
open Q8.Repair Q8.Incidence Q8.Orbit
open scoped Classical
variable {n : ℕ} {d : Margin n} (i : Index d)

private def live (x : Cell n) := H (full i).fst x.1 x.2 = true
private def ink (x : Cell n) := (full i).fst.1.val x.1 x.2
private def step (x : Cell n) := (rm (full i) x).swap
private def turn (x : Cell n) := step i (step i x)

private theorem live_swap (x : Cell n) (h : live i x) : live i x.swap := by
  show H (Cover.liftEnds i.fst) x.2 x.1 = true
  exact (congrFun (Cover.diff_bit i.fst x.1) x.2).symm.trans h

private theorem ink_swap (x : Cell n) : ink i x.swap = ink i x :=
  i.fst.1.property.sym x.2 x.1

private theorem live_step (x : Cell n) (h : live i x) : live i (step i x) :=
  live_swap i _ (atCell_mem (full i) (.inl x.1) x.2 h)

private theorem ink_row (x : Cell n) (h : live i x) :
    ink i (rm (full i) x) ≠ ink i x :=
  atCell_opp (full i) (.inl x.1) x.2 h

private theorem ink_step (x : Cell n) (h : live i x) :
    ink i (step i x) ≠ ink i x := by
  rw [step,ink_swap]
  exact ink_row i x h

private theorem ink_turn (x : Cell n) (h : live i x) :
    ink i (turn i x) = ink i x := by
  have b : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by decide
  exact b _ _ _ (ink_step i _ (live_step i x h)) (ink_step i x h)

private theorem ink_iterate (x : Cell n) (h : live i x) (j : ℕ) :
    ink i ((turn i)^[j] x) = ink i x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih (turn i x) (live_step i _ (live_step i x h)),ink_turn i x h]

private theorem no_reflection (x : Cell n) (h : live i x) (j : ℕ) :
    (turn i)^[j] x ≠ x.swap := by
  induction j generalizing x with
  | zero =>
    intro e
    have eq : x.1 = x.2 := congrArg Prod.fst e
    change H (full i).fst x.1 x.2 = true at h
    rw [eq,Q8.Partition.diff_iff] at h
    exact h (((full i).fst.1.property.diag _).trans ((full i).fst.2.property.diag _).symm)
  | succ j ih =>
    intro e
    have comm : Function.Commute (turn i) (step i) := fun _ => rfl
    rw [Function.iterate_succ_apply,turn,(comm.iterate_left j) (step i x)] at e
    apply ih _ (live_step i x h)
    have g : rm (full i) ((turn i)^[j] (step i x)) = x := by
      simpa only [step,Prod.swap_swap] using congrArg Prod.swap e
    rw [step,Prod.swap_swap]
    apply (rm_inv (full i)).injective
    rw [rm_inv]
    exact g

private theorem turn_apply (x : Cell n) :
    turn i x = cm (full i) (rm (full i) x) := by
  unfold turn step
  rw [swap_row i (rm (full i) x).swap,Prod.swap_swap]

private theorem normal (x y : Cell n) (h : Reach (full i) x y) :
    (∃ j : ℕ, (turn i)^[j] x = y) ∨ (∃ j : ℕ, (turn i)^[j] x = rm (full i) y) := by
  let S := fun z => ∃ j : ℕ, (turn i)^[j] x = z
  have forward (z) (hz : S z) : S (turn i z) := by
    obtain ⟨j,rfl⟩ := hz
    exact ⟨j+1,Function.iterate_succ_apply' _ _ _⟩
  let f : {z // S z} → {z // S z} := fun z => ⟨turn i z,forward _ z.property⟩
  have inj : Function.Injective f := by
    intro a b e
    have g : turn i a = turn i b := congrArg Subtype.val e
    rw [turn_apply,turn_apply] at g
    exact Subtype.ext ((rm_inv _).injective ((cm_inv _).injective g))
  have back (z) (hz : S z) : S (rm (full i) (cm (full i) z)) := by
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj ⟨z,hz⟩
    have he : turn i u = z := congrArg Subtype.val hu
    rw [← he,turn_apply,cm_inv,rm_inv]
    exact u.property
  apply h (fun z => S z ∨ S (rm (full i) z)) _ _ (Or.inl ⟨0,rfl⟩)
  · intro z hz
    rw [rm_inv]
    exact hz.symm
  · intro z hz
    rcases hz with hz|hz
    · exact Or.inr (back _ hz)
    · have g := forward _ hz
      rw [turn_apply,rm_inv] at g
      exact Or.inl g

theorem no_swap (x : Cell n) (h : H (full i).fst x.1 x.2 = true) :
    ¬ Reach (full i) x x.swap := by
  intro g
  rcases normal i _ _ g with ⟨j,hj⟩ | ⟨j,hj⟩
  · exact no_reflection i x h j hj
  · apply ink_row i _ (live_swap i x h)
    rw [← hj,ink_iterate i x h,ink_swap]
end Undir.Lift
