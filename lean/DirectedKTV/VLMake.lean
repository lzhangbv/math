import DirectedKTV.VLBase
noncomputable section
namespace Q8.Rev
open Grid Bridge Intervals Repair Moves Classical Assemble Orbit Incidence Partition LocalShort Kernel Sharp Tight Finset
variable {n : ℕ} {r c : Margin n} {d : Arc n} {t : Index r c} {D : List (Arc n)}

private theorem pinned {i j : ℕ} {w : Corner} (o : Ordered t D)
    (hd : d ∈ D) (p : Place d i j w) (l m : Fin n) :
    Weighted.Pins t (frame d i j w l m) := by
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

theorem make_tag {i j : ℕ} {w : Corner} {a : Key n} {U V : State r c}
    {D : Decode r c} {P L F : List (Arc n)}
    (h : Ordered t P) (eq : P = L ++ d :: F) (p : Place d i j w)
    (raw : Raw r c (d.grid (state t.fst.1.val L) w) (d.a w.1) (d.b w.2))
    (ord : c (d.a w.1) ≤ c (d.b w.2))
    (box : a.box = frame d i j w (d.u i) (d.v j))
    (ex : explains D a U V (d.grid (state t.fst.1.val L) w)) : tag D t U V a := by
  let l := d.u i
  let m := d.v j
  let b := frame d i j w l m
  let Z := d.grid (state t.fst.1.val L) w
  refine ⟨?_,⟨b,Z,companion t.fst.1.val t.fst.2.val Z,t.fst.1.val (root b).1 (root b).2⟩,
    ⟨p.entries l m h.plan eq,raw,ord,rfl,h.plan.prefix_compatible eq p.inside,
    opposite p h eq l m,rfl,d,h.component d (by simp [eq]) _ (p.used l m),p.used l m,?_⟩,box.symm,ex⟩
  · rw [box]; exact pinned h (by simp [eq]) p _ _
  intro x hx least no
  have th := (h.threshold eq x hx least).1
  have off : ¬d.chosen w x.1 x.2 := fun g => no (Arc.chosen_used p.inside g)
  change d.grid (state t.fst.1.val L) w x.1 x.2 ≠ _ ↔ _
  rw [h.plan.prefix_bits eq p.inside,th]
  simp only [off,or_false]
  split <;> simp_all only [ne_eq,Bool.not_eq_self,not_false_eq_true,not_true_eq_false,iff_true,iff_false]

end Q8.Rev
