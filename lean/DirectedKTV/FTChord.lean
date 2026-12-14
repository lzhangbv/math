import DirectedKTV.FTSix

/-! If the six-cycle is not an induced triangle, an allowed chord splits it
    into two switches. The original third-matching test identifies one
    of the two missing labels from a traversed switch. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {X Y : State r c} {x y z a b d : Fin n}

def Link2 (X Y : State r c) (x y z a b d : Fin n) :=
  (y=b ∨ z=d) ∧ ∃ U, Step X U x y a d ∧ Step U Y x z a b

theorem Six.changed (h : Six X Y x y z a b d) (i j : Fin n) :
    X.val i j ≠ Y.val i j ↔
    ((i=x ∧ j=b) ∨ (i=y ∧ j=d) ∨ (i=z ∧ j=a)) ∨
    ((i=x ∧ j=d) ∨ (i=y ∧ j=a) ∨ (i=z ∧ j=b)) := by
  rw [← h.del,← h.add]
  unfold loss
  cases X.val i j <;> cases Y.val i j <;> decide

private theorem off {i j} (h : loss X.val Y.val i j) : i ≠ j := by
  rintro rfl
  have g := h.1
  simp [X.property.diag] at g

theorem Six.bits (h : Six X Y x y z a b d) :
    loss X.val Y.val x b ∧ loss X.val Y.val y d ∧ loss X.val Y.val z a ∧
    loss Y.val X.val x d ∧ loss Y.val X.val y a ∧ loss Y.val X.val z b :=
  ⟨(h.del _ _).mpr (.inl ⟨rfl,rfl⟩),
   (h.del _ _).mpr (.inr (.inl ⟨rfl,rfl⟩)),
   (h.del _ _).mpr (.inr (.inr ⟨rfl,rfl⟩)),
   (h.add _ _).mpr (.inl ⟨rfl,rfl⟩),
   (h.add _ _).mpr (.inr (.inl ⟨rfl,rfl⟩)),
   (h.add _ _).mpr (.inr (.inr ⟨rfl,rfl⟩))⟩

theorem Six.endpt (h : Six X Y x y z a b d) :
    rect (rect X.val x y a d) x z a b = Y.val := by
  funext i j
  have eq := h.changed i j
  have xy := h.xy
  have yz := h.yz
  have xz := h.xz
  have ab := h.ab
  have bd := h.bd
  have ad := h.ad
  unfold rect
  split_ifs <;> grind

private theorem commute (M : Table n) (x y z a b d : Fin n) :
    rect (rect M x z a b) x y a d = rect (rect M x y a d) x z a b := by
  funext i j
  unfold rect
  split_ifs <;> rfl

theorem Six.chord (h : Six X Y x y z a b d) (hxa : x ≠ a) :
    ∃ x y z a b d, Link2 X Y x y z a b d := by
  have overlap := h.overlap.resolve_left hxa
  obtain ⟨xb,yd,za,xd,ya,zb⟩ := h.bits
  cases e : X.val x a
  · obtain ⟨U,g₁⟩ := alt X x z a b false hxa (off xb) (off za) (off zb)
      e xb.1 zb.2 za.1
    obtain ⟨V,g₂⟩ := alt U x y a d true hxa (off xd) (off ya) (off yd)
      (by simp [g₁.eq,rect,e])
      (by simp [g₁.eq,rect,h.ad.symm,h.bd.symm,xd.2])
      (by simp [g₁.eq,rect,h.xy.symm,h.yz,yd.1])
      (by simp [g₁.eq,rect,h.xy.symm,h.yz,ya.2])
    have hv : V=Y := Subtype.ext (by rw [g₂.eq,g₁.eq,commute,h.endpt])
    exact ⟨x,z,y,a,d,b,overlap.symm,U,g₁,hv ▸ g₂⟩
  · obtain ⟨U,g₁⟩ := alt X x y a d true hxa (off xd) (off ya) (off yd)
      e xd.2 yd.1 ya.2
    obtain ⟨V,g₂⟩ := alt U x z a b false hxa (off xb) (off za) (off zb)
      (by simp [g₁.eq,rect,e])
      (by simp [g₁.eq,rect,h.ab.symm,h.bd,xb.1])
      (by simp [g₁.eq,rect,h.xz.symm,h.yz.symm,zb.2])
      (by simp [g₁.eq,rect,h.xz.symm,h.yz.symm,za.1])
    have hv : V=Y := Subtype.ext (by rw [g₂.eq,g₁.eq,h.endpt])
    exact ⟨x,y,z,a,b,d,overlap,U,g₁,hv ▸ g₂⟩

theorem two_or_triangle (hp : possible 3 X Y) :
    (∃ x y z a b d, Link2 X Y x y z a b d) ∨ Triangle X.val Y.val := by
  obtain ⟨x,y,z,a,b,d,h⟩ := six_of_proposal hp
  by_cases xa : x=a
  · by_cases yb : y=b
    · by_cases zd : z=d
      · subst a b d
        obtain ⟨xb,yd,za,xd,ya,zb⟩ := h.bits
        refine .inr ⟨x,y,z,xb.1,yd.1,za.1,xd.2,zb.2,ya.2,
          xb.2,yd.2,za.2,xd.1,zb.1,ya.1,?_⟩
        intro i j hn
        by_contra he
        have eq := (h.changed i j).mp he
        have ne : i ≠ j := by rintro rfl; exact he ((X.property.diag _).trans (Y.property.diag _).symm)
        grind
      · exact .inl (h.rotate.rotate.chord zd)
    · exact .inl (h.rotate.chord yb)
  · exact .inl (h.chord xa)

end Q8.Force
