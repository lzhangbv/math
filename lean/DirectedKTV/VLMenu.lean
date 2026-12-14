import DirectedKTV.VLBase

/-! The six labels of a record. In the matching-deleted bipartite host
the ambient label set can have size larger than either shore. We therefore
charge the first missing label to its own shore. -/
noncomputable section
namespace Q8.Rev
open Finset Repair Kernel Incidence Partition Moves Sharp
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {U V : State r c} {a : Key m}
  {t : Index r c}

private theorem active_cell {i j : Fin m} (h : H t.fst i j = true) :
    i ∈ Reduced.active r ∧ j ∈ Reduced.active c := by
  have ne := (diff_iff t i j).mp h
  by_cases e : t.fst.1.val i j = true
  · exact Reduced.occupied_active (A:=t.fst.1) e
  have e' : t.fst.2.val i j = true := by
    cases h' : t.fst.2.val i j <;> simp_all
  exact Reduced.occupied_active (A:=t.fst.2) e'

theorem pins_active (h : Weighted.Pins t a.box) :
    a.j ∈ Reduced.active r ∧ a.z ∈ Reduced.active c ∧ a.s ∈ Reduced.active r ∧
    a.x ∈ Reduced.active c ∧ a.x' ∈ Reduced.active c ∧ a.y ∈ Reduced.active c := by
  have u := h.ha
  have v := h.hb
  have u' := atCell_mem t (.inl (a.box.1 0)) (a.box.2 0) h.ha
  have v' := atCell_mem t (.inl (a.box.1 1)) (a.box.2 2) h.hb
  rw [h.first] at u'
  rw [h.second] at v'
  have s := active_cell (t:=t) u
  have j := active_cell (t:=t) v
  have x := active_cell (t:=t) (i:=a.box.1 0) (j:=a.box.2 1) u'
  have y := active_cell (t:=t) (i:=a.box.1 1) (j:=a.box.2 3) v'
  cases hv : a.vert <;> simp [Key.box,hv] at s j x y <;> tauto

theorem display4 (h : Switch U.val V.val) : (display U V).card ≤ 4 := by
  obtain ⟨p,q,x,y,_,_,_,_,_,_,_,_,out⟩ := h
  have sub : display U V ⊆ ({p,q,x,y} : Finset _) := by
    intro i hi
    simp only [mem_insert,mem_singleton]
    rcases mem_union.mp hi with h|h
    · obtain ⟨j,e⟩ := (mem_filter.mp h).2
      by_contra! no
      exact e (out i j (fun g => g.1.elim no.1 no.2.1))
    · obtain ⟨j,e⟩ := (mem_filter.mp h).2
      by_contra! no
      exact e (out j i (fun g => g.2.elim no.2.2.1 no.2.2.2))
  apply (card_le_card sub).trans
  have u := card_insert_le p {q,x,y}
  have v := card_insert_le q {x,y}
  have w := card_insert_le x {y}
  rw [card_singleton] at w
  omega

theorem display6 (h : Triangle U.val V.val) : 3 ≤ (display U V).card := by
  obtain ⟨p,q,k,u,v,w,_,_,_,u',v',w',_⟩ := h
  have xy : p ≠ q := fun e => by subst q; exact Bool.false_ne_true ((U.property.diag p).symm.trans u)
  have yz : q ≠ k := fun e => by subst k; exact Bool.false_ne_true ((U.property.diag q).symm.trans v)
  have zx : k ≠ p := fun e => by subst p; exact Bool.false_ne_true ((U.property.diag k).symm.trans w)
  have sub : ({p,q,k} : Finset _) ⊆ display U V := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    apply mem_union.mpr
    left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hi with rfl|rfl|rfl
    · exact ⟨q,by rw [u,u'];decide⟩
    · exact ⟨k,by rw [v,v'];decide⟩
    · exact ⟨p,by rw [w,w'];decide⟩
  have num : ({p,q,k} : Finset _).card = 3 := by simp [xy,yz,zx.symm]
  exact num.ge.trans (card_le_card sub)

abbrev Four (m : ℕ) := Fin m × Fin m × Fin m × Fin m
def core (a : Key m) : Four m := (a.s,a.x,a.x',a.y)
def triplesOn (A : Finset (Fin m)) := A ×ˢ A ×ˢ A

def fourWords (R C A : Finset (Fin m)) : Finset (Four m) :=
  (R.biUnion fun s => {s} ×ˢ triplesOn (insert s A)) ∪
  (C.biUnion fun x => A ×ˢ triplesOn (insert x A))

theorem four_mem (h : Weighted.Pins t a.box) (g : short4 a U V) :
    core a ∈ fourWords (Reduced.active r) (Reduced.active c) (display U V) := by
  obtain ⟨_,z,hs,hx,hw,hy⟩ := pins_active h
  obtain ⟨l,hl⟩ := g.2
  have L : {a.s,a.x,a.x',a.y} ⊆ insert l (display U V) := hl
  simp only [insert_subset_iff,singleton_subset_iff] at L
  by_cases e : a.s = l
  · apply mem_union.mpr; left
    exact mem_biUnion.mpr ⟨a.s,hs,by simpa [core,triplesOn,e] using L.2⟩
  apply mem_union.mpr; right
  have m' : a.s ∈ display U V := (mem_insert.mp L.1).resolve_left e
  by_cases g : l ∈ Reduced.active c
  · exact mem_biUnion.mpr ⟨l,g,mem_product.mpr ⟨m',mem_product.mpr
      ⟨L.2.1,mem_product.mpr ⟨L.2.2.1,L.2.2.2⟩⟩⟩⟩
  have step {j : Fin m} (u : j ∈ Reduced.active c) (v : j ∈ insert l (display U V)) :
      j ∈ insert a.z (display U V) := by
    rcases mem_insert.mp v with rfl|v'
    · exact (g u).elim
    exact mem_insert_of_mem v'
  exact mem_biUnion.mpr ⟨a.z,z,mem_product.mpr ⟨m',mem_product.mpr
    ⟨step hx L.2.1,mem_product.mpr ⟨step hw L.2.2.1,step hy L.2.2.2⟩⟩⟩⟩

theorem four_size {R C A : Finset (Fin m)} (hr : R.card ≤ n) (hc : C.card ≤ n)
    (ha : A.card ≤ 4) : (fourWords R C A).card ≤ 625 * n := by
  have tr (s) : (triplesOn (insert s A)).card ≤ 125 := by
    have h : (insert s A).card ≤ 5 := by have := card_insert_le s A;omega
    rw [triplesOn,card_product,card_product]
    exact Nat.mul_le_mul h (Nat.mul_le_mul h h)
  unfold fourWords
  apply (card_union_le _ _).trans
  have p : (R.biUnion fun s => {s} ×ˢ triplesOn (insert s A)).card ≤ n * 125 := by
    apply card_biUnion_le.trans
    trans ∑ _ ∈ R, 125
    · exact sum_le_sum fun s _ => by simpa using tr s
    simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hr
  have q : (C.biUnion fun s => A ×ˢ triplesOn (insert s A)).card ≤ n * 500 := by
    apply card_biUnion_le.trans
    trans ∑ _ ∈ C, 500
    · exact sum_le_sum fun s _ => by rw [card_product]; exact Nat.mul_le_mul ha (tr s)
    simp only [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hc
  omega
end Q8.Rev
