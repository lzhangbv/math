import DirectedKTV.FTChord
import DirectedKTV.FPotential

/-! A switch exposes two row labels and two column labels. Enumerate all
    possible orders and one additional active label. Each choice decodes at
    most fourteen ordered endpoint pairs, across all four schedule types. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Cube Q8.Unified Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {U V : State r c} {i j a b : Fin n}

def rows (U V : State r c) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, U.val i j ≠ V.val i j
def cols (U V : State r c) : Finset (Fin n) :=
  univ.filter fun j => ∃ i, U.val i j ≠ V.val i j
def labelsPool (r c : Margin n) := Reduced.active r ∪ Reduced.active c
def tuples (U V : State r c) :=
  rows U V ×ˢ rows U V ×ˢ cols U V ×ˢ cols U V ×ˢ labelsPool r c

theorem tuples_card (h : Switch U.val V.val) :
    (tuples U V).card ≤ 16 * ((Reduced.active r).card + (Reduced.active c).card) := by
  obtain ⟨p,q,x,y,_,_,_,_,_,_,_,_,hout⟩ := h
  have hr : (rows U V).card ≤ 2 := by
    have hs : rows U V ⊆ {p,q} := by
      intro u hu
      obtain ⟨v,hne⟩ := (mem_filter.mp hu).2
      simp only [mem_insert,mem_singleton]
      by_contra hn
      exact hne (hout u v (fun e => hn e.1))
    have h' := card_insert_le p {q}
    rw [card_singleton] at h'
    exact (card_le_card hs).trans h'
  have hc : (cols U V).card ≤ 2 := by
    have hs : cols U V ⊆ {x,y} := by
      intro v hv
      obtain ⟨u,hne⟩ := (mem_filter.mp hv).2
      simp only [mem_insert,mem_singleton]
      by_contra hn
      exact hne (hout u v (fun e => hn e.2))
    have h' := card_insert_le x {y}
    rw [card_singleton] at h'
    exact (card_le_card hs).trans h'
  simp only [tuples,card_product]
  exact (Nat.mul_le_mul hr (Nat.mul_le_mul hr
    (Nat.mul_le_mul hc (Nat.mul_le_mul hc (card_union_le _ _))))).trans (by ring_nf;omega)

theorem Step.in_tuples (h : Step U V i j a b) {l : Fin n} (hl : l ∈ labelsPool r c) :
    (i,j,a,b,l) ∈ tuples U V := by
  have diff (x y) (hx : x=i ∨ x=j) (hy : y=a ∨ y=b) :
      U.val x y ≠ V.val x y := by simp [h.eq,rect,hx,hy]
  simp only [tuples,mem_product,rows,cols,mem_filter,mem_univ,true_and]
  exact ⟨⟨a,diff i a (.inl rfl) (.inl rfl)⟩,⟨a,diff j a (.inr rfl) (.inl rfl)⟩,
    ⟨i,diff i a (.inl rfl) (.inl rfl)⟩,⟨i,diff i b (.inl rfl) (.inr rfl)⟩,hl⟩

theorem Step.extraI (h : Step U V i j a b) : i ∈ labelsPool r c :=
  mem_union.mpr (.inl h.active.1)
theorem Step.extraJ (h : Step U V i j a b) : j ∈ labelsPool r c :=
  mem_union.mpr (.inl h.active.2.1)
theorem Step.extraA (h : Step U V i j a b) : a ∈ labelsPool r c :=
  mem_union.mpr (.inr h.active.2.2.1)
theorem Step.extraB (h : Step U V i j a b) : b ∈ labelsPool r c :=
  mem_union.mpr (.inr h.active.2.2.2)

-- Generated slots from the two, three and four step templates.
def decode (M N : Table n) (i j a b l : Fin n) : Finset (Table n × Table n) :=
  {(M, rect N i l a j),
   (M, rect N i b a l),
   (rect M i b a l, N),
   (rect M i l a j, N),
   (M, rect (rect N b j i a) a j b i),
   (rect M a j b i, rect N b j i a),
   (rect (rect M a j b i) b j i a, N),
   (M, rect (rect N a i j b) j a i b),
   (rect M j a i b, rect N a i j b),
   (rect (rect M j a i b) a i j b, N),
   (M, rect (rect (rect N l j i a) a j l i) i j b l),
   (rect M a j b l, rect (rect N b j i a) a j l i),
   (rect (rect M a j b i) b j i l, rect N b j l a),
   (rect (rect (rect M l j b i) b j i l) i j l a, N)}

def menu (U V : State r c) := (tuples U V).biUnion fun p =>
  decode U.val V.val p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def Uses (X Y U V : State r c) := Switch U.val V.val ∧ (X.val,Y.val) ∈ menu U V

theorem Step.use {X Y : State r c} (h : Step U V i j a b) {l : Fin n}
    (hl : l ∈ labelsPool r c) (entry : (X.val,Y.val) ∈ decode U.val V.val i j a b l) :
    Uses X Y U V :=
  ⟨h.sw,mem_biUnion.mpr ⟨_,h.in_tuples hl,entry⟩⟩

private theorem dsize (M N : Table n) (i j a b l : Fin n) :
    (decode M N i j a b l).card ≤ 14 := by
  unfold decode
  repeat' apply (card_insert_le _ _).trans; apply Nat.succ_le_succ
  simp

theorem menu_size (h : Switch U.val V.val) :
    (menu U V).card ≤ 224 * ((Reduced.active r).card + (Reduced.active c).card) := by
  apply card_biUnion_le.trans
  trans ∑ _ ∈ tuples U V, 14
  · exact sum_le_sum fun p _ => dsize _ _ _ _ _ _ _
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have := tuples_card h
  omega

variable {X Y : State r c}

theorem slot0 (M N : Table n) (i j a b l : Fin n) :
    (M, rect N i l a j) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inl trivial

theorem slot1 (M N : Table n) (i j a b l : Fin n) :
    (M, rect N i b a l) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inl trivial)

theorem slot2 (M N : Table n) (i j a b l : Fin n) :
    (rect M i b a l, N) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inl trivial))

theorem slot3 (M N : Table n) (i j a b l : Fin n) :
    (rect M i l a j, N) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))

theorem slot4 (M N : Table n) (i j a b l : Fin n) :
    (M, rect (rect N b j i a) a j b i) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))

theorem slot5 (M N : Table n) (i j a b l : Fin n) :
    (rect M a j b i, rect N b j i a) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))

theorem slot6 (M N : Table n) (i j a b l : Fin n) :
    (rect (rect M a j b i) b j i a, N) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))

theorem slot7 (M N : Table n) (i j a b l : Fin n) :
    (M, rect (rect N a i j b) j a i b) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))

theorem slot8 (M N : Table n) (i j a b l : Fin n) :
    (rect M j a i b, rect N a i j b) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))

theorem slot9 (M N : Table n) (i j a b l : Fin n) :
    (rect (rect M j a i b) a i j b, N) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))

theorem slot10 (M N : Table n) (i j a b l : Fin n) :
    (M, rect (rect (rect N l j i a) a j l i) i j b l) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))

theorem slot11 (M N : Table n) (i j a b l : Fin n) :
    (rect M a j b l, rect (rect N b j i a) a j l i) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial)))))))))))

theorem slot12 (M N : Table n) (i j a b l : Fin n) :
    (rect (rect M a j b i) b j i l, rect N b j l a) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))))))))))

theorem slot13 (M N : Table n) (i j a b l : Fin n) :
    (rect (rect (rect M l j b i) b j i l) i j l a, N) ∈ decode M N i j a b l := by
  simp only [decode,mem_insert,mem_singleton]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (trivial)))))))))))))

end Q8.Force
