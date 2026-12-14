import DirectedKTV.ReducedRates

/-! A labelled bipartition. The sampling sets include zero-degree copies. -/
noncomputable section
namespace Q8.Bip
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

structure Shores (r c : Margin n) where
  U : Finset (Fin n)
  V : Finset (Fin n)
  disjoint : Disjoint U V
  out : Reduced.active r ⊆ U
  inn : Reduced.active c ⊆ V

variable (s : Shores r c)

theorem outside_row (A : State r c) (i : Fin n) (hi : i ∉ s.U) (j : Fin n) :
    A.val i j = false := Reduced.inactive_rows A i (fun h => hi (s.out h)) j

theorem outside_col (A : State r c) (j : Fin n) (hj : j ∉ s.V) (i : Fin n) :
    A.val i j = false := Reduced.inactive_cols A j (fun h => hj (s.inn h)) i

include s in
theorem no_triangle {A B : State r c} : ¬ Triangle A.val B.val := by
  rintro ⟨i,j,k,e,f,_⟩
  have h := s.inn (Reduced.occupied_active (A:=A) e).2
  have g := s.out (Reduced.occupied_active (A:=A) f).1
  exact disjoint_left.mp s.disjoint g h

def indicator (u : Finset (Fin n)) : Margin n := fun i => if i ∈ u then 1 else 0
@[simp] theorem active_indicator (u : Finset (Fin n)) : Reduced.active (indicator u) = u := by
  ext i
  by_cases h : i ∈ u <;> simp [Reduced.active,indicator,h]

def tickets := Reduced.activeTickets 2 (indicator s.U) (indicator s.V)

theorem ticket_count :
    (tickets s).card = 2 * s.U.card.choose 2 * s.V.card.choose 2 := by
  rw [tickets,Reduced.ticket_count,active_indicator,active_indicator,pairs_two]
  ring

theorem mem (p : Ticket n 2) :
    p ∈ tickets s ↔ p.fst.1.val ⊆ s.U ∧ p.fst.2.val ⊆ s.V := by
  simp [tickets,Reduced.activeTickets,Reduced.Eligible]

/-- Every pair of two-element subsets gives precisely two ordered choices. -/
theorem choices (q : Pick n 2 × Pick n 2) :
    ((tickets s).filter fun p => p.fst = q).card =
      if q.1.val ⊆ s.U ∧ q.2.val ⊆ s.V then 2 else 0 := by
  rw [tickets,Reduced.choices,pairs_two]
  simp [Reduced.goodSides]

theorem eligible {A B : State r c} {p : Ticket n 2} (h : Goes p A B) : p ∈ tickets s := by
  have e := (mem_filter.mp (Reduced.eligible_of_goes h)).2
  exact (mem s p).mpr ⟨e.1.trans s.out,e.2.trans s.inn⟩

theorem no_loop {p : Ticket n 2} (hp : p ∈ tickets s) (i j : Fin n)
    (h : old p i j ∨ new p i j) : i ≠ j := by
  have e := (mem s p).mp hp
  have g : i ∈ p.fst.1.val ∧ j ∈ p.fst.2.val := by
    rcases h with h|h
    · exact ⟨(row_set p i).mpr ⟨j,h⟩,(col_set p j).mpr ⟨i,h⟩⟩
    · exact ⟨(row_set (rev p) i).mpr ⟨j,h⟩,(col_set (rev p) j).mpr ⟨i,h⟩⟩
  intro eq
  subst j
  exact disjoint_left.mp s.disjoint (e.1 g.1) (e.2 g.2)

theorem ready_iff {p : Ticket n 2} (hp : p ∈ tickets s) (A : State r c) :
    Ready p A ↔ (∀ i j, old p i j → A.val i j = true) ∧
      (∀ i j, new p i j → A.val i j = false) := by
  refine ⟨fun h => ⟨fun i j e => (h.occupied i j e).2, fun i j e => (h.free i j e).2⟩,?_⟩
  intro h
  exact ⟨fun h₂ => by contradiction,fun i j e => ⟨no_loop s hp i j (.inl e),h.1 i j e⟩,
    fun i j e => ⟨no_loop s hp i j (.inr e),h.2 i j e⟩⟩

end Q8.Bip
