import DirectedKTV.UndirBase

/-! An ordered quadruple chooses a perfect matching for deletion and
a distinct matching for insertion. Entries are changed symmetrically. -/
noncomputable section
namespace Undir
open Q8.Repair Q8.Kernel Q8.Proposal Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : State d} {p q : Quad n}

def Across (p : Quad n) (i j : Fin n) :=
  ((i = p 0 ∨ i = p 1) ∧ (j = p 2 ∨ j = p 3)) ∨
  ((j = p 0 ∨ j = p 1) ∧ (i = p 2 ∨ i = p 3))

def toggle (p : Quad n) (X : Table n) : Table n :=
  fun i j => if Across p i j then !(X i j) else X i j

theorem separate (p : Quad n) (i : Fin n) (h : i = p 0 ∨ i = p 1) :
    ¬(i = p 2 ∨ i = p 3) := by
  rintro (u|u) <;> rcases h with v|v <;> have he := p.injective (v.symm.trans u) <;> contradiction

private theorem two_bits {f g : Fin n → Bool} {a b : Fin n}
    (hd : f a ≠ f b) (hg : ∀ i, g i = if i = a ∨ i = b then !(f i) else f i) :
    (∑ i, (g i).toNat) = ∑ i, (f i).toNat := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap a b) (fun i => (f i).toNat))
  apply Finset.sum_congr rfl
  intro i _
  rw [hg]
  by_cases ha : i = a
  · subst i
    rw [Equiv.swap_apply_left,ite_eq_left (.inl rfl)]
    revert hd
    cases f a <;> cases f b <;> decide
  by_cases hb : i = b
  · subst i
    rw [Equiv.swap_apply_right,ite_eq_left (.inr rfl)]
    revert hd
    cases f a <;> cases f b <;> decide
  simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem exact_toggle (h : readyQ A.val p) : Exact d (toggle p A.val) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have hn : ¬Across p i i := by
      rintro (⟨u,v⟩|⟨u,v⟩) <;> exact separate p i u v
    simp [toggle,hn,A.property.diag]
  · intro i j
    have iff : Across p i j ↔ Across p j i := or_comm
    simp only [toggle,iff,A.property.sym i j]
  · intro j
    refine Eq.trans ?_ (A.property.cols j)
    by_cases hj : j = p 2 ∨ j = p 3
    · have hn : ¬(j = p 0 ∨ j = p 1) := fun hh => separate p j hh hj
      apply two_bits (a:=p 0) (b:=p 1)
      · rcases hj with rfl|rfl <;> simp [ha,hb,hc,hd]
      · intro x; simp [toggle,Across,hj,hn]
    by_cases hk : j = p 0 ∨ j = p 1
    · apply two_bits (a:=p 2) (b:=p 3)
      · rw [A.property.sym _ j,A.property.sym (p 3) j]
        rcases hk with rfl|rfl <;> simp [ha,hb,hc,hd]
      · intro x; simp [toggle,Across,hj,hk]
    simp [col,toggle,Across,hj,hk]

def run (A : State d) (p : Quad n) : State d :=
  if h : readyQ A.val p then ⟨toggle p A.val, exact_toggle h⟩ else A

def Switch (A B : State d) : Prop :=
  ∃ p : Quad n, readyQ A.val p ∧ toggle p A.val = B.val

theorem run_spec (hne : A ≠ B) : run A p = B ↔ readyQ A.val p ∧ toggle p A.val = B.val := by
  unfold run
  split
  · rename_i h
    exact ⟨fun he => ⟨h,congrArg Subtype.val he⟩,fun h' => Subtype.ext h'.2⟩
  · rename_i h
    simp [h,hne]

theorem Switch.ne (h : Switch A B) : A ≠ B := by
  rintro rfl
  obtain ⟨p,⟨hp,_⟩,e⟩ := h
  have a := congrFun (congrFun e (p 0)) (p 2)
  simp [toggle,Across,hp] at a

def rev (p : Quad n) := quad (p 0) (p 1) (p 3) (p 2)
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))

theorem rev_inv (p : Quad n) : rev (rev p) = p := by
  ext j; fin_cases j <;> rfl

theorem run_rev (hne : A ≠ B) (h : run A p = B) : run B (rev p) = A := by
  obtain ⟨⟨ha,hb,hc,hd⟩,e⟩ := (run_spec hne).mp h
  apply (run_spec hne.symm).mpr
  rw [← e]
  constructor
  · change toggle p A.val (p 0) (p 3) = true ∧
      toggle p A.val (p 0) (p 2) = false ∧ toggle p A.val (p 1) (p 2) = true ∧
      toggle p A.val (p 1) (p 3) = false
    simp [toggle,Across,ha,hb,hc,hd]
  · funext i j
    have he : Across (rev p) i j ↔ Across p i j := by
      change ((i = p 0 ∨ i = p 1) ∧ (j = p 3 ∨ j = p 2)) ∨
        ((j = p 0 ∨ j = p 1) ∧ (i = p 3 ∨ i = p 2)) ↔ _
      unfold Across; grind
    simp only [toggle,he]
    split <;> simp

theorem rev_hold (hne : run A p ≠ A) : run A (rev p) = A := by
  obtain ⟨⟨_,hb,_⟩,_⟩ := (run_spec (p:=p) hne.symm).mp rfl
  have hn : ¬readyQ A.val (rev p) := fun h => by
    have hh : A.val (p 0) (p 3) = true := h.1
    rw [hb] at hh; contradiction
  simp [run,hn]

theorem Switch.symm (h : Switch A B) : Switch B A := by
  have hne := h.ne
  obtain ⟨p,h⟩ := h
  exact ⟨rev p, (run_spec hne.symm).mp (run_rev hne ((run_spec hne).mpr h))⟩

end Undir
