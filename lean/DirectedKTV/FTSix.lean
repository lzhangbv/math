import DirectedKTV.FTSim

/-! Normal form of a successful ordered pair of disjoint triple matchings. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {X Y : State r c} {x y z a b d : Fin n}

def loss (X Y : Table n) (x y : Fin n) := X x y = true ∧ Y x y = false

structure Six (X Y : State r c) (x y z a b d : Fin n) : Prop where
  xy : x ≠ y
  yz : y ≠ z
  xz : x ≠ z
  ab : a ≠ b
  bd : b ≠ d
  ad : a ≠ d
  overlap : x=a ∨ y=b ∨ z=d
  del : ∀ i j, loss X.val Y.val i j ↔ (i=x ∧ j=b) ∨ (i=y ∧ j=d) ∨ (i=z ∧ j=a)
  add : ∀ i j, loss Y.val X.val i j ↔ (i=x ∧ j=d) ∨ (i=y ∧ j=a) ∨ (i=z ∧ j=b)

theorem Six.rotate (h : Six X Y x y z a b d) : Six X Y y z x b d a := by
  refine ⟨h.yz,h.xz.symm,h.xy.symm,h.bd,h.ad.symm,h.ab.symm,?_,?_,?_⟩
  · have := h.overlap; grind
  · intro i j; rw [h.del]; grind
  · intro i j; rw [h.add]; grind

private theorem vertices {s : Pick n 3} (x y z : ↥s.val) (xy : x ≠ y) (yz : y ≠ z)
    (xz : x ≠ z) : s.val = {x.val,y.val,z.val} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff,x.property,y.property,z.property,and_self]
  · rw [(mem_powersetCard.mp s.property).2]
    simp [show x.val ≠ y.val from fun h => xy (Subtype.ext h),
      show y.val ≠ z.val from fun h => yz (Subtype.ext h),
      show x.val ≠ z.val from fun h => xz (Subtype.ext h)]

private theorem edge_iff {s t : Pick n 3} (f : ↥s.val ≃ ↥t.val) (x y z : ↥s.val)
    (es : s.val = {x.val,y.val,z.val}) (i j : Fin n) :
    edge f i j ↔ (i=x.val ∧ j=(f x).val) ∨ (i=y.val ∧ j=(f y).val) ∨
      (i=z.val ∧ j=(f z).val) := by
  constructor
  · rintro ⟨hi,rfl⟩
    have hh := hi
    rw [es] at hh
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl <;> simp
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨x.property,rfl⟩
  · exact ⟨y.property,rfl⟩
  · exact ⟨z.property,rfl⟩

theorem six_of_proposal (hp : possible 3 X Y) : ∃ x y z a b d, Six X Y x y z a b d := by
  obtain ⟨⟨⟨s,t⟩,⟨⟨f,g⟩,diff⟩⟩,hp⟩ := hp
  obtain ⟨u,hu,hv⟩ := hp.common rfl
  change u ∈ s.val at hu
  change u ∈ t.val at hv
  let x : ↥s.val := ⟨u,hu⟩
  let y := f.symm (g x)
  let z := f.symm (g y)
  have fy : f y = g x := f.apply_symm_apply _
  have fz : f z = g y := f.apply_symm_apply _
  have xy : x ≠ y := fun e => diff x ((congrArg f e).trans fy)
  have yz : y ≠ z := fun e => diff y ((congrArg f e).trans fz)
  have xz : x ≠ z := by
    intro e
    have outside : ∃ w : ↥s.val, w ≠ x ∧ w ≠ y := by
      by_contra hn
      have sub : s.val ⊆ {x.val,y.val} := by
        intro i hi
        let v : ↥s.val := ⟨i,hi⟩
        by_cases h : v=x
        · exact mem_insert.mpr (.inl (congrArg Subtype.val h))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Subtype.val
            (show v=y from by_contra fun a => hn ⟨v,h,a⟩))))
      have bound := card_le_card sub
      rw [(mem_powersetCard.mp s.property).2] at bound
      have c' := card_insert_le x.val {y.val}
      rw [card_singleton] at c'
      omega
    obtain ⟨v,vx,vy⟩ := outside
    let w' := f.symm (g v)
    have hw' : f w' = g v := f.apply_symm_apply _
    have wx' : w' ≠ x := by
      intro eq
      apply vy
      exact g.injective (hw'.symm.trans ((congrArg f (eq.trans e)).trans fz))
    have wy' : w' ≠ y := fun eq => vx (g.injective
      (hw'.symm.trans ((congrArg f eq).trans fy)))
    have e' : w'=v := by
      have hwv := (vertices x y v xy vy.symm vx.symm).subset w'.property
      simp only [mem_insert,mem_singleton] at hwv
      rcases hwv with h|h|h
      · exact (wx' (Subtype.ext h)).elim
      · exact (wy' (Subtype.ext h)).elim
      · exact Subtype.ext h
    exact diff v ((congrArg f e'.symm).trans hw')
  have es := vertices x y z xy yz xz
  have gz : g z = f x := by
    let w := f.symm (g z)
    have hw : f w = g z := f.apply_symm_apply _
    have wm := es.subset w.property
    simp only [mem_insert,mem_singleton] at wm
    rcases wm with h|h|h
    · exact hw.symm.trans (congrArg f (Subtype.ext h))
    · exact (xz (g.injective (fy.symm.trans ((congrArg f (Subtype.ext h).symm).trans hw)))).elim
    · exact (yz (g.injective (fz.symm.trans ((congrArg f (Subtype.ext h).symm).trans hw)))).elim
  let a := f z
  let b := f x
  let d := f y
  have ab := f.injective.ne xz.symm
  have bd := f.injective.ne xy
  have ad := f.injective.ne yz.symm
  have et := vertices a b d ab bd ad
  have ov : x.val = a.val := by
    change x.val ∈ t.val at hv
    rw [et] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h|h|h
    · exact h
    · have e : X.val x.val b.val = true := ((hp.del _ _).mp ⟨x.property,rfl⟩).1
      rw [← h,X.property.diag] at e
      contradiction
    · have e : Y.val x.val d.val = true := ((hp.add _ _).mp ⟨x.property,congrArg Subtype.val fy.symm⟩).2
      rw [← h,Y.property.diag] at e
      contradiction
  refine ⟨x.val,y.val,z.val,a.val,b.val,d.val,fun e => xy (Subtype.ext e),
    fun e => yz (Subtype.ext e),fun e => xz (Subtype.ext e),fun e => ab (Subtype.ext e),
    fun e => bd (Subtype.ext e),fun e => ad (Subtype.ext e),.inl ov,?_,?_⟩
  · intro i j
    exact (hp.del i j).symm.trans (edge_iff f x y z es i j)
  · intro i j
    have eq := edge_iff g x y z es i j
    rw [← fy,← fz,gz] at eq
    exact (and_comm.trans (hp.add i j).symm).trans eq

end Q8.Force
