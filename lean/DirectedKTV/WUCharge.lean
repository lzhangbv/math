import DirectedKTV.WUGrid

/-! Charge a short connection from the exposed end of each switch. -/
noncomputable section
namespace Undir.Rev
open Q8.Assemble Q8.Grid Q8.Sharp Q8.Partition Q8.Intervals Undir.Project
open Q8.Repair (Table Margin companion)
open Q8.Weighted (mult Pins)
open scoped Classical
variable {n : ℕ} {d : Margin n} {a : Arc n} {D L F : List (Arc n)}
    {t : Lift.Index d} {i j : ℕ} {w : Corner} {G : State d → ℝ}

def lip (t : Lift.Index d) (g : State d → ℝ) :=
  ∀ x y k, k ∈ menu x y → tag x y k t →
    |g x - g y| ≤ (mult (Lift.full t) k.box)⁻¹

def locatedAt (t : Lift.Index d) (q : Box n) (R : Table n) :=
  ∃ L red, Record.Valid t q R L red ∧ Pins (Lift.full t) q ∧
    Raw d L (q.2 2) (q.2 0) ∧ d (q.2 0) ≤ d (q.2 2)

theorem leg {h : Bool} {s x xp y j z : Fin n} {A B M : Table n} {X Y : State d}
    {q : Box n} (hg : lip t G)
    (a : oriented d h A x y) (b : oriented d h B xp y)
    (o : ordered d h x y) (o' : ordered d h xp y)
    (ha : value d h x y A = X.val) (hb : value d h xp y B = Y.val)
    (eq : B = flip s x xp A) (ax : A s x = h) (az : A s xp = !h)
    (hm : M = flip j y z A)
    (hq : ∀ l, (key h l j z s x xp y).box = q) (hr : locatedAt t q M) :
    |G X - G Y| ≤ 2 * (mult (Lift.full t) q)⁻¹ := by
  obtain ⟨_,p⟩ := pivot a o ha
  obtain ⟨_,p'⟩ := pivot b o' hb
  obtain ⟨C,u,v⟩ := short p p' eq ax az
  have k : 0 ≤ (mult (Lift.full t) q)⁻¹ := by unfold mult; positivity
  obtain ⟨m,red,valid,pins,near,ord⟩ := hr
  have step1 : |G X-G C| ≤ (mult (Lift.full t) q)⁻¹ := by
    rcases u with rfl|g
    · simpa using k
    let K := key h false j z s x xp y
    have h1 : K.accepts X C M := ⟨A,a,o,ha,hm⟩
    rw [←hq false]
    refine hg X C K (visible g) ⟨M,m,red,h1,?_⟩
    unfold K; rw [hq false]
    exact ⟨valid,pins,near,ord⟩
  have step2 : |G C-G Y| ≤ (mult (Lift.full t) q)⁻¹ := by
    rcases v with rfl|g
    · simpa using k
    let K := key h true j z s x xp y
    have h1 : K.accepts C Y M := by
      refine ⟨B,b,o',hb,?_⟩
      change M = flip j y z (flip s x xp B)
      rw [eq,inverse,hm]
    rw [←hq true]
    refine hg C Y K (visible g) ⟨M,m,red,h1,?_⟩
    unfold K; rw [hq true]
    exact ⟨valid,pins,near,ord⟩
  rw [two_mul]
  exact (abs_sub_le (G X) (G C) (G Y)).trans (add_le_add step1 step2)

end Undir.Rev
namespace Q8.Weighted
open Grid Bridge Intervals Repair Moves Classical Assemble Orbit Incidence Partition LocalShort Kernel Sharp Tight Finset
variable {n : ℕ} {r c : Margin n} {A B C : Table n}
variable {d : Arc n} {t : Index r c} {D L F : List (Arc n)}

theorem markU {i j : ℕ} {w : Corner} (o : Ordered t D)
    (hd : d ∈ D) (p : Place d i j w) (l m : Fin n) :
    Pins t (frame d i j w l m) := by
  have vd := o.plan.valid d hd
  have lk := o.linked d hd
  have sf := (p.first _ _).mp ⟨rfl,.inl rfl⟩
  have bt := (p.second _ _).mp ⟨rfl,.inl rfl⟩
  have bt' := (p.second _ _).mp ⟨rfl,.inr rfl⟩
  have a := congrArg Prod.snd (lk.rowS i p.hi)
  have b := congrArg Prod.snd (lk.rowT j p.hj)
  change atCell t (.inl (d.u i)) (d.a i) = d.a (i+1) at a
  change atCell t (.inl (d.v j)) (d.b (j+1)) = d.b j at b
  have sep (x : Fin n) (hx : (d.T j).touches (d.v j) x) :
      (d.u i,d.a w.1) ≠ (d.v j,x) := by
    intro eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    exact vd.steps.disjFB i p.hi j p.hj _ _ sf (by rw [u,v]; exact hx)
  refine ⟨(diff_iff t _ _).mpr (vd.diff _ _ (.inl ⟨i,p.hi,sf⟩)),
    (diff_iff t _ _).mpr (vd.diff _ _ (.inr ⟨j,p.hj,bt⟩)),?_,?_,sep _ bt,sep _ bt'⟩
  · change atCell t (.inl (d.u i)) (d.a w.1) = d.a (other i w.1)
    rcases p.xy.1 with h|h
    · simpa [other,h] using a
    · simp [other,h,← a,atCell_inv t (.inl (d.u i)) _]
  · change atCell t (.inl (d.v j)) (d.b w.2) = d.b (other j w.2)
    rcases p.xy.2 with h|h
    · simp [other,h,← b,atCell_inv t (.inl (d.v j)) _]
    · simpa [other,h] using b

end Q8.Weighted

namespace Undir.Rev
open Q8.Assemble Q8.Grid Q8.Sharp Q8.Partition Q8.Intervals Undir.Project
open Q8.Repair (Table Margin companion)
open Q8.Weighted (mult Pins)
open scoped Classical
variable {n : ℕ} {d : Margin n} {a : Arc n} {D L F : List (Arc n)}
    {t : Lift.Index d} {i j : ℕ} {w : Corner} {G : State d → ℝ}

theorem witness (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (p : Place a i j w) (u : Fin n)
    (neg : Raw d (grid t a L w) (a.a w.1) (a.b w.2))
    (ord : d (a.a w.1) ≤ d (a.b w.2)) :
    locatedAt t (frame a i j w u u) (grid t a L w) := by
  have v := Lift.visibility o eq vis p.inside
  have ag := sym_comp t.fst.1.property.toGraph t.fst.2.property.toGraph
    (show Q8.Repair.Compatible t.fst.1.val t.fst.2.val (a.grid (state t.fst.1.val L) w)
    from o.plan.prefix_compatible eq p.inside)
  exact ⟨_,_,Record.make o eq p u u v,
    Q8.Weighted.markU o (by simp [eq]) p u u,
    comp_raw t.fst.1.property t.fst.2.property neg ag,ord⟩
end Undir.Rev
