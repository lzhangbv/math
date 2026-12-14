import DirectedKTV.VRFlip

/-! The preferred chord and the missing-label certificate in Lemma 4.1. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel LocalShort Finset Moves Force
open scoped Classical
variable {m : ℕ} {r c : Margin m} {A B : Table m} {X Y : State r c}
  {s x z y i j : Fin m} {d : Bool} {a : Key m}

theorem rect_seen (e : Step X Y s i x y) :
    ({s,i,x,y} : Finset _) ⊆ display X Y := by
  have p : X.val s x ≠ Y.val s x := by simp [e.eq,rect]
  have q : X.val i y ≠ Y.val i y := by simp [e.eq,rect]
  intro k hk
  simp only [mem_insert,mem_singleton] at hk
  simp only [display,rows,cols,mem_union,mem_filter,mem_univ,true_and]
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inl ⟨x,p⟩
  · exact .inl ⟨y,q⟩
  · exact .inr ⟨s,p⟩
  · exact .inr ⟨i,q⟩

theorem first_ok (e : Step X Y a.s i a.x a.y) : short4 a X Y := by
  refine ⟨e.sw,a.x',?_⟩
  intro k hk
  apply mem_insert.mpr
  by_cases h : k=a.x'
  · exact .inl h
  apply Or.inr
  apply rect_seen e
  simp only [mem_insert,mem_singleton] at hk ⊢
  tauto

theorem last_ok (e : Step X Y a.s j a.x' a.y) : short4 a X Y := by
  refine ⟨e.sw,a.x,?_⟩
  intro k hk
  apply mem_insert.mpr
  by_cases h : k=a.x
  · exact .inl h
  apply Or.inr
  apply rect_seen e
  simp only [mem_insert,mem_singleton] at hk ⊢
  tauto

private theorem split_eq (si : s ≠ i) (sj : s ≠ j) (xz : x ≠ z) (xy : x ≠ y) (zy : z ≠ y)
    (A : Table m) : rect (flipRow i x y A) s i x y =
      rect (flipRow j z y (flipRow s x z A)) s j z y := by
  funext p q
  simp only [rect,flipRow]
  cases A p q <;> grind (splits := 16)

private theorem exch (s i j x z y : Fin m) (A : Table m) :
    rect (rect A s i x y) s j z y = rect (rect A s j z y) s i x y := by
  funext p q; simp only [rect]; split <;> split <;> rfl

set_option maxHeartbeats 800000 in
theorem six_distinct (all : [a.s,a.x,a.x',a.y,i,j].Nodup)
    (p : Pivot A X i a.x a.y d) (q : Pivot B Y j a.x' a.y d)
    (e : B = flipRow a.s a.x a.x' A) (ax : A a.s a.x = d) (az : A a.s a.x' = !d) :
    Joined a X Y := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,or_false,
    not_or,List.nodup_nil,and_true] at all
  obtain ⟨⟨sx,sz,sy,si,sj⟩,⟨xz,xy,xi,xj⟩,⟨zy,zi,zj⟩,⟨yi,yj⟩,ij⟩ := all
  obtain ⟨ex,ar,ay⟩ := p.spec xy
  obtain ⟨ey,bz,byy⟩ := q.spec zy
  have idem : rect X.val a.s i a.x a.y = rect Y.val a.s j a.x' a.y := by
    rw [ex,ey,e]; exact split_eq si sj xz xy zy A
  have hx : X.val a.s a.x = d := by simp [ex,flipRow,si,ax]
  have hz : X.val a.s a.x' = !d := by simp [ex,flipRow,si,az]
  have hr : X.val i a.y = d := by simp [ex,flipRow,ay]
  have ha : X.val i a.x = !d := by simp [ex,flipRow,ar]
  have ht : X.val j a.x' = d := by
    rw [←bz,ex,e]; simp [flipRow,(Ne.symm ij),(Ne.symm sj)]
  have hb : X.val j a.y = !d := by
    rw [←byy,ex,e]; simp [flipRow,(Ne.symm ij),(Ne.symm sj)]
  right
  by_cases hc : X.val a.s a.y = !d
  · obtain ⟨U,h1⟩ := alt X a.s i a.x a.y d sx sy (Ne.symm xi) (Ne.symm yi) hx hc hr ha
    obtain ⟨V,h2⟩ := alt U a.s j a.x' a.y (!d) sz sy (Ne.symm zj) (Ne.symm yj)
      (by simp [h1.eq,rect,(Ne.symm xz),zy,hz]) (by simp [h1.eq,rect,hc])
      (by simp [h1.eq,rect,(Ne.symm sj),(Ne.symm ij),hb]) (by simp [h1.eq,rect,(Ne.symm sj),(Ne.symm ij),ht])
    have ve : V=Y := Subtype.ext (by rw [h2.eq,h1.eq,idem,rect_rect])
    exact ⟨U,.inr (first_ok h1),.inr (last_ok (ve ▸ h2))⟩
  · have hc' : X.val a.s a.y = d := by cases d <;> simpa using hc
    obtain ⟨U,h1⟩ := alt X a.s j a.x' a.y (!d) sz sy (Ne.symm zj) (Ne.symm yj) hz
      (by simpa using hc') hb (by simpa using ht)
    obtain ⟨V,h2⟩ := alt U a.s i a.x a.y d sx sy (Ne.symm xi) (Ne.symm yi)
      (by simp [h1.eq,rect,xz,xy,hx]) (by simp [h1.eq,rect,hc'])
      (by simp [h1.eq,rect,(Ne.symm si),ij,hr]) (by simp [h1.eq,rect,(Ne.symm si),ij,ha])
    have ve : V=Y := Subtype.ext (by rw [h2.eq,h1.eq,exch,idem,rect_rect])
    exact ⟨U,.inr (last_ok h1),.inr (first_ok (ve ▸ h2))⟩

set_option maxHeartbeats 1200000 in
theorem short (p : Pivot A X i a.x a.y d) (q : Pivot B Y j a.x' a.y d)
    (e : B = flipRow a.s a.x a.x' A) (ax : A a.s a.x = d) (az : A a.s a.x' = !d)
    (sx : a.s ≠ a.x) (sz : a.s ≠ a.x') : Joined a X Y := by
  let U := [a.s,a.x,a.x',a.y,i,j]
  by_cases he : U.Nodup
  · exact six_distinct he p q e ax az
  have card : U.toFinset.card ≤ 5 := by
    have le : U.toFinset.card ≤ 6 := List.toFinset_card_le _
    have hn : U.toFinset.card ≠ 6 := fun eq => he
      ((Multiset.toFinset_card_eq_card_iff_nodup (m:=(U:Multiset (Fin m)))).mp eq)
    omega
  have sub : region a i j ⊆ U.toFinset := by
    intro l hl
    simp [region,U] at hl ⊢
    tauto
  refine small_join sx sz ?_ ?_ ((card_le_card sub).trans card)
  · intro l k ne
    by_cases ha : A l k = X.val l k
    · by_cases hb : B l k = Y.val l k
      · have h : l=a.s ∧ (k=a.x ∨ k=a.x') := by
          by_contra hn
          exact ne (ha.symm.trans ((show A l k = B l k by simp [e,flipRow,hn]).trans hb))
        simp only [mem_insert,mem_singleton]; tauto
      have := q.atCell _ _ hb
      simp only [mem_insert,mem_singleton]; tauto
    have := p.atCell _ _ ha
    simp only [mem_insert,mem_singleton]; tauto
  have h := p.dist
  have mid : ham A B ≤ 2 := e ▸ flip_bound a.s a.x a.x' A
  rw [ham_symm] at h
  have := q.dist
  have := ham_tri X.val A Y.val
  have := ham_tri A B Y.val
  omega
end Q8.Rev
