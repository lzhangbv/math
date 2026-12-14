import DirectedKTV.ULiftBase
import DirectedKTV.USym
import DirectedKTV.Ledger

/-! Single-copy incidence coloring for a symmetrized prefix. -/
noncomputable section
namespace Undir.Record
open Q8 Q8.Repair Q8.Incidence Q8.Orbit Q8.Assemble Q8.Partition Q8.Sharp Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}

def colour (b : Box n) (R : Table n) (v j : Fin n) : Bool := stain b R j v

/-- Test the least oriented cell in the union of two conjugate orbits.
A separate marker for the conjugate orbit is unnecessary. -/
def First (t : Lift.Index d) (x : Cell n) : Prop :=
  Coding.Least (Lift.full t) x ∧
    ∀ y : Cell n, Reach (Lift.full t) x.swap y → Mask.cellId n x ≤ Mask.cellId n y

structure Valid (t : Lift.Index d) (b : Box n) (R L : Table n) (red : Bool) : Prop where
  comp : L = companion t.fst.1.val t.fst.2.val R
  agree : Compatible t.fst.1.val t.fst.2.val R
  opp : ∀ v j, H (Lift.full t).fst v j = true →
    colour b R v (atCell (Lift.full t) (.inl v) j) ≠ colour b R v j
  anchor : t.fst.1.val (root b).1 (root b).2 = red
  active : ∃ a : Arc n, (∀ y : Cell n, a.used y.1 y.2 ↔ Reach (Lift.full t) (root b) y) ∧
    a.used (root b).1 (root b).2 ∧
    ∀ x : Cell n, H (Lift.full t).fst x.1 x.2 = true → First t x →
      ¬a.used x.1 x.2 → ¬a.used x.2 x.1 →
      (R x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔ (Mask.cellId n x).val < key a)

variable {t : Lift.Index d} {b : Box n} {R L : Table n} {red : Bool}
theorem Valid.support (h : Valid t b R L red) : H (Lift.full t).fst = delta R L := by
  rw [h.comp,delta_comp]
  rfl

private theorem merge_opp {x x' u u' v v' : Bool} (hx : x ≠ x') (hu : u ≠ u') (hv : v ≠ v') :
    (if x = u then v else u) ≠ (if x' = u' then v' else u') := by
  revert hx hu hv
  cases x <;> cases x' <;> cases u <;> cases u' <;> cases v <;> cases v' <;> decide

variable {D A F : List (Arc n)} {a : Arc n} {i j : ℕ} {w : Grid.Corner}
theorem colour_opp (h : Ordered (Lift.full t) D) (eq : D = A ++ a :: F)
    (p : Place a i j w) (l m : Fin n)
    (vis : ∀ u v, a.used u v →
      Sym t.fst.1.val (a.grid (state t.fst.1.val A) w) u v =
        a.grid (state t.fst.1.val A) w u v)
    (v s : Fin n) (hs : H (Lift.full t).fst v s = true) :
    let Z := a.grid (state t.fst.1.val A) w
    let b := frame a i j w l m
    let R := Sym t.fst.1.val Z
    colour b R v (atCell (Lift.full t) (.inl v) s) ≠ colour b R v s := by
  intro Z box X
  let q := atCell (Lift.full t) (.inr v) s
  have hf := Lift.coherent t v s
  have hc : bit (H (Lift.full t).fst) (.inr v) s = true := by
    change bit (H (Cover.liftEnds t.fst)) (.inr v) s = true
    rw [← Cover.diff_bit]
    exact hs
  have hc' : stain box Z q v ≠ stain box Z s v :=
    Q8.Sharp.opposite p h eq l m (.inr v) s hc
  have hr' : Z v q ≠ Z v s := by
    unfold q
    rw [← hf]
    exact Q8.Sharp.opposite p h eq l m (.inl v) s hs
  have hx' : t.fst.1.val q v ≠ t.fst.1.val s v := atCell_opp (Lift.full t) (.inr v) s hc
  have hm : a ∈ D := by simp [eq]
  have ha : a.used q v ↔ a.used s v := by
    constructor
    · intro hq
      have hh := (h.closed hm (cm (Lift.full t) (s,v)) hq).2
      rw [cm_inv] at hh
      exact hh
    · exact fun hh => (h.closed hm (s,v) hh).2
  rw [hf]
  change stain box X q v ≠ stain box X s v
  by_cases active : a.used s v
  · have same (u : Fin n) (hu : a.used u v) : stain box X u v = stain box Z u v := by
      unfold stain
      rw [show X u v = Z u v from vis u v hu]
    rw [same q (ha.mpr active),same s active]
    exact hc'
  have off (u : Fin n) (hu : ¬a.used u v) (Y : Table n) : stain box Y u v = Y u v := by
    have hS : ¬(a.S i).touches u v := fun g => hu (.inl ⟨_,p.hi,g⟩)
    have hT : ¬(a.T j).touches u v := fun g => hu (.inr ⟨_,p.hj,g⟩)
    unfold box
    rw [p.stain_eq,ite_eq_right hS,ite_eq_right hT]
  rw [off q (mt ha.mp active),off s active] at hc' ⊢
  exact merge_opp hx' hc' hr'
end Undir.Record
