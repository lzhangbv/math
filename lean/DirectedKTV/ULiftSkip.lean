import DirectedKTV.ULiftOrbit
import DirectedKTV.USym

/-!
# Visible or already processed

On the first of two transpose components, symmetrization agrees with
the directed grid at all cells of the component. On the second one,
every transposed cell has already been processed.
-/
noncomputable section
namespace Undir.Lift
open Q8 Q8.Repair Q8.Incidence Q8.Orbit Q8.Assemble Q8.Partition Q8.Bridge
open scoped Classical
variable {n : ℕ} {d : Margin n} {D L F : List (Arc n)} {a : Arc n}

def Visible (a : Arc n) (L : List (Arc n)) :=
  ∀ u v, a.used u v → ¬covered L v u

theorem dichotomy {t : Index d} (h : Ordered (full t) D) (eq : D = L ++ a :: F) :
    Visible a L ∨ (∀ u v, a.used u v → covered L v u) := by
  by_cases vis : Visible a L
  · exact Or.inl vis
  right
  unfold Visible at vis
  push Not at vis
  obtain ⟨i,j,hij,b,hb,hb'⟩ := vis
  intro u v huv
  have hr : Reach (full t) (i,j) (u,v) :=
    (h.component a (by simp [eq]) (i,j) hij (u,v)).mp huv
  have hr' := swap_reach hr
  exact ⟨b,hb,(h.component b (by simp [eq,hb]) (j,i) hb' (v,u)).mpr hr'⟩

theorem apart {t : Index d} (h : Ordered (full t) D) (ha : a ∈ D)
    {u v} (hu : a.used u v) : ¬a.used v u := by
  intro hv
  have hd := (h.plan.valid a ha).diff u v hu
  exact no_swap t (u,v) ((diff_iff (full t) u v).mpr hd)
    ((h.component a ha (u,v) hu (v,u)).mp hv)

theorem visibility {t : Index d} (h : Ordered (full t) D) (eq : D = L ++ a :: F)
    (vis : Visible a L) {w : Grid.Corner} (hw : Inside a.p a.q w) :
    ∀ u v, a.used u v →
      Sym t.fst.1.val (a.grid (state t.fst.1.val L) w) u v =
      a.grid (state t.fst.1.val L) w u v := by
  intro u v hu
  have off := apart h (a:=a) (by simp [eq]) hu
  have not_used : ¬(Intervals.Uses a.S w.1 v u ∨ Intervals.Uses a.T w.2 v u) := by
    rintro (⟨j,hj,g⟩ | ⟨j,hj,g⟩)
    · exact off (.inl ⟨j,lt_of_lt_of_le hj hw.1,g⟩)
    · exact off (.inr ⟨j,lt_of_lt_of_le hj hw.2,g⟩)
  have rev : a.grid (state t.fst.1.val L) w v u = t.fst.1.val u v := by
    have hg := (h.plan.active eq).1.toggle w hw v u
    rw [ite_eq_right not_used] at hg
    refine hg.trans ?_
    rw [state,ite_eq_right (vis u v hu)]
    exact t.fst.1.property.sym v u
  unfold Sym
  split
  next hg => exact rev.trans hg
  · rfl

end Undir.Lift
