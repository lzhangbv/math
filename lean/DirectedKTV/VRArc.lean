import DirectedKTV.VRLeg

/-! The two possible directions of a leg adjacent to the negative corner. -/
noncomputable section
namespace Q8.Rev
open Grid Bridge Intervals Repair Moves Assemble Orbit Incidence Partition Kernel Sharp Tight Finset
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {t : Index r c} {g : Table m → ℝ}
  {d : Arc m} {D L F : List (Arc m)} {i j : ℕ} {w : Corner}

def point (d : Arc m) (A : Table m) (w : Corner) :=
  fixAt (d.grid A w) (d.a w.1) (d.b w.2)

variable (o : Ordered t D) (eq : D=L++d::F)
  (st : Circuit t.fst.1.val t.fst.2.val (state t.fst.1.val L) d.p d.q d.S d.T)
  (raw : ∀ w : Corner, Inside d.p d.q w →
      Raw r c (d.grid (state t.fst.1.val L) w) (d.a w.1) (d.b w.2))
  (hg : lip n decoder t g)
include o eq st raw hg

theorem hleg (pl : Place d i j w) (ho : c (d.b w.2) ≤ c (d.a w.1))
    (hv : c (d.b w.2) ≤ c (d.a (other i w.1))) (hm : c (d.a w.1) ≤ c (d.b (other j w.2))) :
    |g (point d (state t.fst.1.val L) w) -
      g (point d (state t.fst.1.val L) (other i w.1,w.2))| ≤ horFee n t d i j := by
  let a : Key m := ⟨false,d.u i,d.v j,d.a w.1,d.a (other i w.1),d.b w.2,d.b (other j w.2)⟩
  have pw := raw w pl.inside
  have pv := raw _ (sideH pl).inside
  let X : State r c := ⟨_,(fixed pw ho).1⟩
  let Y : State r c := ⟨_,(fixed pv hv).1⟩
  obtain ⟨u,p⟩ := horizontal pw ho
  obtain ⟨v,q⟩ := horizontal pv hv
  have h := jumpH t.fst.1.property.diag t.fst.2.property.diag st pl
  have k := jumpV t.fst.1.property.diag t.fst.2.property.diag st pl
  have path := short (a:=a) (X:=X) (Y:=Y) p q h.eq h.one h.two h.sx h.sy
  refine charge (M:=d.grid (state t.fst.1.val L) (w.1,other j w.2))
    (y:=d.b j) (z:=d.b (j+1)) hg path ?_ ?_ ?_ ?_
  · simpa [decoder,a,X,(fixed pw ho).2.1] using k.eq
  · simp [decoder,a,Y,(fixed pv hv).2.1]
    simp [h.eq,k.eq]
  · intro U V e
    exact make_tag o eq (sideV pl) (raw _ (sideV pl).inside) hm
      (by simp [a,Key.box,frame,other_back pl.xy.2]) e
  exact pl.xy.2.imp (congrArg d.b) (congrArg d.b)

theorem vleg (pl : Place d i j w) (ho : c (d.b w.2) ≤ c (d.a w.1))
    (hv : c (d.b (other j w.2)) ≤ c (d.a w.1)) (hm : c (d.a (other i w.1)) ≤ c (d.b w.2)) :
    |g (point d (state t.fst.1.val L) w) -
      g (point d (state t.fst.1.val L) (w.1,other j w.2))| ≤ verFee n t d i j := by
  let a : Key m := ⟨true,d.v j,d.u i,d.b w.2,d.b (other j w.2),d.a w.1,d.a (other i w.1)⟩
  have pw := raw w pl.inside
  have pv := raw _ (sideV pl).inside
  let X : State r c := ⟨_,(fixed pw ho).1⟩
  let Y : State r c := ⟨_,(fixed pv hv).1⟩
  obtain ⟨u,p⟩ := vertical pw ho
  obtain ⟨v,q⟩ := vertical pv hv
  have h := jumpV t.fst.1.property.diag t.fst.2.property.diag st pl
  have k := jumpH t.fst.1.property.diag t.fst.2.property.diag st pl
  have path := short (a:=a) (X:=X) (Y:=Y) p q h.eq h.one h.two h.sx h.sy
  refine charge (M:=d.grid (state t.fst.1.val L) (other i w.1,w.2))
    (y:=d.a i) (z:=d.a (i+1)) hg path ?_ ?_ ?_ ?_
  · simpa [decoder,a,X,(fixed pw ho).2.1] using k.eq
  · simp [decoder,a,Y,(fixed pv hv).2.1]
    simp [h.eq,k.eq]
  · intro U V e
    exact make_tag o eq (sideH pl) (raw _ (sideH pl).inside) hm
      (by simp [a,Key.box,frame,other_back pl.xy.1]) e
  exact pl.xy.1.imp (congrArg d.a) (congrArg d.a)
end Q8.Rev
