import DirectedKTV.WUKey
/-! Adjacent projected corners differ by precisely two unordered cells. -/
noncomputable section
namespace Undir.Rev
open Q8 Q8.Assemble Q8.Grid Q8.Sharp Q8.Partition Q8.Intervals Undir.Project
open Q8.Repair (Table Margin)
open scoped Classical
variable {n : ℕ} {d : Margin n} {a : Arc n} {D L F : List (Arc n)}
    {t : Lift.Index d} {i j : ℕ} {w : Corner}

def hor (i : ℕ) (w : Corner) : Corner := (other i w.1,w.2)
def ver (j : ℕ) (w : Corner) : Corner := (w.1,other j w.2)

theorem opp {i m : ℕ} (h : m = i ∨ m = i+1) : other i m = i ∨ other i m = i+1 := by
  rcases h with rfl|rfl <;> simp [other]
theorem invol {i m : ℕ} (h : m = i ∨ m = i+1) : other i (other i m) = m := by
  rcases h with rfl|rfl <;> simp [other]
theorem hp (p : Place a i j w) : Place a i j (hor i w) :=
  ⟨p.hi,p.hj,opp p.xy.1,p.xy.2⟩
theorem vp (p : Place a i j w) : Place a i j (ver j w) :=
  ⟨p.hi,p.hj,p.xy.1,opp p.xy.2⟩

private theorem off {S : ℕ → Step n} {u v : Fin n} {m : ℕ}
    (h : m = i ∨ m = i+1) (hn : ¬ (S i).touches u v) :
    Uses S (other i m) u v ↔ Uses S m u v := by
  constructor
  · rintro ⟨k,hk,hg⟩
    have ne : k ≠ i := by rintro rfl;contradiction
    exact ⟨k,by unfold other at hk; split at hk <;> omega,hg⟩
  rintro ⟨k,hk,hg⟩
  have ne : k ≠ i := by rintro rfl;contradiction
  exact ⟨k,by unfold other; split <;> omega,hg⟩

private theorem sym_update {s x z : Fin n} {X A B : Table n}
    (hx : Graph X)
    (h1 : ∀ u v, (u = s ∧ (v=x ∨ v=z)) → Sym X B u v = !(Sym X A u v))
    (h2 : ∀ u v, ¬(u = s ∧ (v=x ∨ v=z)) → B u v = A u v) :
    Sym X B = flip s x z (Sym X A) := by
  funext u v
  by_cases h : area s x z u v
  · rw [flip,ite_eq_left h]
    rcases h with h|h
    · exact h1 u v h
    rw [sym_apply hx u v,sym_apply hx u v,h1 v u h]
  rw [flip,ite_eq_right h]
  unfold Sym
  rw [h2 u v (fun g => h (.inl g)),h2 v u (fun g => h (.inr g))]

theorem horizontal (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (p : Place a i j w) :
    grid t a L (hor i w) = flip (a.u i) (a.a w.1) (a.a (other i w.1)) (grid t a L w) := by
  apply sym_update t.fst.1.property.toGraph
  · intro u v h
    have e := (p.first u v).mp h
    have b : a.used u v := .inl ⟨i,p.hi,e⟩
    erw [Lift.visibility o eq vis (hp p).inside _ _ b,Lift.visibility o eq vis p.inside _ _ b,
      o.plan.bitS eq (hp p).inside p.hi e, o.plan.bitS eq p.inside p.hi e]
    rcases p.xy.1 with h|h <;> simp [hor,other,h]
  intro u v h
  have e := off p.xy.1 (mt (p.first u v).mpr h)
  erw [o.plan.prefix_bits eq (hp p).inside,o.plan.prefix_bits eq p.inside]
  simp only [Arc.chosen,hor,e]
  split <;> simp_all only [ite_true,ite_false]

theorem vertical (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (p : Place a i j w) :
    grid t a L (ver j w) = flip (a.v j) (a.b w.2) (a.b (other j w.2)) (grid t a L w) := by
  apply sym_update t.fst.1.property.toGraph
  · intro u v h
    have e := (p.second u v).mp h
    have b : a.used u v := .inr ⟨j,p.hj,e⟩
    erw [Lift.visibility o eq vis (vp p).inside _ _ b,Lift.visibility o eq vis p.inside _ _ b,
      o.plan.bitT eq (vp p).inside p.hj e, o.plan.bitT eq p.inside p.hj e]
    rcases p.xy.2 with h|h <;> simp [ver,other,h]
  intro u v h
  have e := off p.xy.2 (mt (p.second u v).mpr h)
  erw [o.plan.prefix_bits eq (vp p).inside,o.plan.prefix_bits eq p.inside]
  simp only [Arc.chosen,ver,e]
  split <;> simp_all only [ite_true,ite_false]

theorem start_bits (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (p : Place a i j w) :
    grid t a L w (a.u i) (a.a w.1) = true ∧ grid t a L w (a.v j) (a.b w.2) = false := by
  have e := p.entries (a.u i) (a.v j) o.plan eq
  have b : a.used (a.v j) (a.b w.2) := .inr ⟨j,p.hj,(p.second _ _).mp ⟨rfl,.inl rfl⟩⟩
  unfold grid
  erw [Lift.visibility o eq vis p.inside _ _ (p.used (a.u i) (a.v j)),
    Lift.visibility o eq vis p.inside _ _ b]
  exact ⟨e.1,e.2.2⟩

theorem finish_bits (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (p : Place a i j w) :
    grid t a L w (a.u i) (a.a (other i w.1)) = false ∧
    grid t a L w (a.v j) (a.b (other j w.2)) = true := by
  have l := (start_bits o eq vis (hp p)).1
  have r := (start_bits o eq vis (vp p)).2
  rw [horizontal o eq vis p] at l
  rw [vertical o eq vis p] at r
  exact ⟨by simpa [hor,flip,area] using l,by simpa [ver,flip,area] using r⟩
end Undir.Rev
