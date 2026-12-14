import DirectedKTV.FTBox
import DirectedKTV.FTCut

/-! Orientation-free rectangle moves and templates for the simulations. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Cube Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {X Y : State r c} {x y z i j a b : Fin n}

structure Step (X Y : State r c) (i j a b : Fin n) : Prop where
  sw : Switch X.val Y.val
  eq : Y.val = rect X.val i j a b
  ij : i ≠ j
  ab : a ≠ b

theorem alt (X : State r c) (i j a b : Fin n) (d : Bool)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (u : X.val i a = d) (v : X.val i b = !d)
    (w : X.val j b = d) (q : X.val j a = !d) : ∃ Y, Step X Y i j a b := by
  cases d
  · have h : Pattern X.val i j b a := ⟨ib,ia,jb,ja,v,u,q,w⟩
    refine ⟨stepBox X _ _ _ _ h,h.switch,?_,h.distinct.1,h.distinct.2.symm⟩
    funext p s
    simp only [stepBox,rect,or_comm (a:=s=b)]
  · have h : Pattern X.val i j a b := ⟨ia,ib,ja,jb,u,v,w,q⟩
    exact ⟨stepBox X _ _ _ _ h,h.switch,rfl,h.distinct.1,h.distinct.2⟩

theorem Step.op (h : Step X Y i j a b) : Step (transpose X) (transpose Y) a b i j := by
  refine ⟨?_,?_,h.ab,h.ij⟩
  · obtain ⟨p,q,u,v,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄,he⟩ := h.sw
    exact ⟨u,v,p,q,h₁,h₄,h₃,h₂,g₁,g₄,g₃,g₂,fun s t hn =>
      he t s (fun e => hn e.symm)⟩
  · funext p q
    simp only [transpose,h.eq,rect,and_comm]

theorem Step.left (h : Step X Y i j a b) : X.val = rect Y.val i j a b := by
  rw [h.eq,rect_rect]
theorem Step.active (h : Step X Y i j a b) :
    i ∈ Reduced.active r ∧ j ∈ Reduced.active r ∧
    a ∈ Reduced.active c ∧ b ∈ Reduced.active c := by
  have x (s t : Fin n) (hs : s=i ∨ s=j) (ht : t=a ∨ t=b) :
      s ∈ Reduced.active r ∧ t ∈ Reduced.active c := by
    cases he : X.val s t
    · apply Reduced.occupied_active (A:=Y)
      simp [h.eq,rect,hs,ht,he]
    · exact Reduced.occupied_active (A:=X) he
  exact ⟨(x i a (.inl rfl) (.inl rfl)).1,(x j a (.inr rfl) (.inl rfl)).1,
    (x i a (.inl rfl) (.inl rfl)).2,(x i b (.inl rfl) (.inr rfl)).2⟩

def Link3 (X Y : State r c) (x y z i : Fin n) :=
  ∃ U V, Step X U z i x y ∧ Step U V y i z x ∧ Step V Y x i y z

def Link4 (X Y : State r c) (x y z i j : Fin n) :=
  ∃ U V W, Step X U x i y j ∧ Step U V z i x y ∧ Step V W y i z x ∧ Step W Y x i j z

structure Oriented (M : Table n) (x y z : Fin n) (d : Bool) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  xz : x ≠ z
  u : M x y = d
  v : M y z = d
  w : M z x = d
  a : M x z = !d
  b : M y x = !d
  c : M z y = !d

variable {d : Bool}

private theorem complete3 (M : Table n) (x y z i : Fin n)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) :
    rect (rect (rect M z i x y) y i z x) x i y z = triFlip M {x,y,z} := by
  funext u v
  by_cases ux : u=x
  · subst u; simp [rect,triFlip,xy,xz,ix.symm]; grind
  by_cases uy : u=y
  · subst u; simp [rect,triFlip,xy.symm,yz,iy.symm]; grind
  by_cases uz : u=z
  · subst u; simp [rect,triFlip,xz.symm,yz.symm,iz.symm]; grind
  by_cases ui : u=i
  · subst u
    by_cases vx : v=x
    · subst v; simp [rect,triFlip,xy,xz,ix,iy,iz]
    by_cases vy : v=y
    · subst v; simp [rect,triFlip,xy.symm,yz,ix,iy,iz]
    by_cases vz : v=z
    · subst v; simp [rect,triFlip,xz.symm,yz.symm,ix,iy,iz]
    simp [rect,triFlip,vx,vy,vz,ux,uy,uz]
  simp [rect,triFlip,ux,uy,uz,ui]

theorem run3 (h : Oriented X.val x y z d) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z)
    (p : X.val i x = !d) (q : X.val i y = d) (s : X.val i z = !d)
    (hy : Y.val = triFlip X.val {x,y,z}) : Link3 X Y x y z i := by
  obtain ⟨U,h₁⟩ := alt X z i x y d h.xz.symm h.yz.symm ix iy h.w h.c q p
  obtain ⟨V,h₂⟩ := alt U y i z x d h.yz h.xy.symm iz ix
    (by simp [h₁.eq,rect,h.yz,iy.symm,h.v])
    (by simp [h₁.eq,rect,h.yz,iy.symm,h.b])
    (by simp [h₁.eq,rect,p])
    (by simp [h₁.eq,rect,h.xz.symm,h.yz.symm,s])
  obtain ⟨W,h₃⟩ := alt V x i y z d h.xy h.xz iy iz
    (by simp [h₂.eq,h₁.eq,rect,h.xy,h.xz,ix.symm,h.u])
    (by simp [h₂.eq,h₁.eq,rect,h.xy,h.xz,ix.symm,h.a])
    (by simp [h₂.eq,h₁.eq,rect,h.xz.symm,h.yz.symm,s])
    (by simp [h₂.eq,h₁.eq,rect,h.yz,h.xy.symm,q])
  have he : W = Y := Subtype.ext (by
    rw [h₃.eq,h₂.eq,h₁.eq,hy,complete3 _ _ _ _ _ h.xy h.yz h.xz ix iy iz])
  exact ⟨U,V,h₁,h₂,he ▸ h₃⟩

private theorem complete4 (M : Table n) (x y z i j : Fin n)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) (jy : j ≠ y) (jz : j ≠ z) :
    rect (rect (rect (rect M x i y j) z i x y) y i z x) x i j z =
      triFlip M {x,y,z} := by
  rw [← complete3 M x y z i xy yz xz ix iy iz]
  funext u v
  by_cases h : u=x ∨ u=i
  · by_cases hv : v=y
    · simp [rect,h,hv,jy.symm,yz,xy.symm]; split_ifs <;> simp
    by_cases hw : v=z
    · simp [rect,h,hw,jz.symm,yz.symm]
    by_cases hj : v=j
    · simp [rect,h,hj,jy,jz]
      split_ifs <;> simp
    simp [rect,h,hv,hw,hj]
  simp [rect,h]

theorem run4 (h : Oriented X.val x y z d) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z)
    (jx : j ≠ x) (jy : j ≠ y) (jz : j ≠ z) (ij : i ≠ j)
    (p : X.val i x = !d) (q : X.val i y = !d) (s : X.val i z = !d)
    (m : X.val i j = d) (v : X.val x j = !d)
    (hy : Y.val = triFlip X.val {x,y,z}) : Link4 X Y x y z i j := by
  obtain ⟨U,h₁⟩ := alt X x i y j d h.xy jx.symm iy ij h.u v m q
  obtain ⟨V,h₂⟩ := alt U z i x y d h.xz.symm h.yz.symm ix iy
    (by simp [h₁.eq,rect,h.xz.symm,iz.symm,h.w])
    (by simp [h₁.eq,rect,h.xz.symm,iz.symm,h.c])
    (by simp [h₁.eq,rect,q])
    (by simp [h₁.eq,rect,h.xy,jx.symm,p])
  obtain ⟨W,h₃⟩ := alt V y i z x d h.yz h.xy.symm iz ix
    (by simp [h₂.eq,h₁.eq,rect,h.yz,h.xy.symm,iy.symm,h.v])
    (by simp [h₂.eq,h₁.eq,rect,h.yz,h.xy.symm,iy.symm,h.b])
    (by simp [h₂.eq,h₁.eq,rect,h.xy,jx.symm,p])
    (by simp [h₂.eq,h₁.eq,rect,h.xz.symm,h.yz.symm,jz.symm,s])
  obtain ⟨Z,h₄⟩ := alt W x i j z d jx.symm h.xz ij iz
    (by simp [h₃.eq,h₂.eq,h₁.eq,rect,h.xy,h.xz,ix.symm,v])
    (by simp [h₃.eq,h₂.eq,h₁.eq,rect,h.xy,h.xz,ix.symm,h.yz.symm,jz.symm,h.a])
    (by simp [h₃.eq,h₂.eq,h₁.eq,rect,h.xz.symm,h.yz.symm,jz.symm,s])
    (by simp [h₃.eq,h₂.eq,h₁.eq,rect,jx,jy,jz,m])
  have he : Z = Y := Subtype.ext (by
    rw [h₄.eq,h₃.eq,h₂.eq,h₁.eq,hy,complete4 _ _ _ _ _ _ h.xy h.yz h.xz ix iy iz jy jz])
  exact ⟨U,V,W,h₁,h₂,h₃,he ▸ h₄⟩

end Q8.Force
