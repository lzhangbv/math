import DirectedKTV.Proposal
import DirectedKTV.Near

/-! The state space and a single unit transfer for loopless simple graphs.
The adjacency matrix stores each undirected edge twice. All degrees in
this development are actual finite sums. -/
noncomputable section
namespace Undir
open Q8.Repair Finset
open scoped Classical

variable {n : ℕ}
structure Graph (A : Table n) : Prop where
  diag : ∀ i, A i i = false
  sym : ∀ i j, A i j = A j i

structure Exact (d : Margin n) (A : Table n) : Prop extends Graph A where
  cols : ∀ i, col A i = d i

structure Raw (d : Margin n) (A : Table n) (x y : Fin n) : Prop extends Graph A where
  cols : ∀ i, col A i + hit y i = d i + hit x i

instance exactDec (d : Margin n) (A : Table n) : Decidable (Exact d A) :=
  Classical.propDecidable _

abbrev State (d : Margin n) := {A : Table n // Exact d A}

variable {d : Margin n} {A B : Table n} {x y t : Fin n}

def shift (A : Table n) (t x y : Fin n) : Table n :=
  fun i j => if i = t then (if j = x then false else if j = y then true else A i j)
    else if j = t then (if i = x then false else if i = y then true else A i j)
    else A i j

theorem shift_graph (hA : Graph A) (htx : t ≠ x) (hty : t ≠ y) :
    Graph (shift A t x y) := by
  constructor
  · intro i
    by_cases hi : i = t
    · subst i; simp [shift,htx,hty,hA.diag]
    · simp [shift,hi,hA.diag]
  · intro i j
    unfold shift
    rw [hA.sym i j]
    by_cases hi : i = t <;> by_cases hj : j = t <;> simp [hi,hj]

theorem changes (i j : Fin n) (hne : A i j ≠ shift A t x y i j) :
    (i = t ∧ (j = x ∨ j = y)) ∨ (j = t ∧ (i = x ∨ i = y)) := by
  unfold shift at hne
  split at hne <;> grind

theorem shift_col (hA : Graph A) (hne : x ≠ y)
    (g : Q8.Sharp.GoodRow A x y t) (j : Fin n) :
    col (shift A t x y) j + hit x j = col A j + hit y j := by
  obtain ⟨hty,hx,hy⟩ := g
  have htx : t ≠ x := by rintro rfl; simp [hA.diag] at hx
  by_cases hj : j = t
  · subst j
    have es (i : Fin n) : shift A t x y i t = move A t x y t i := by
      rw [(shift_graph hA htx hty).sym]
      simp [shift,move]
    have he := sum_congr (s₁ := univ) rfl (fun i _ => move_cell hne hx hy t i)
    simp only [ite_true,sum_add_distrib,sum_hit] at he
    simp only [col,es,hit,htx,hty,ite_false,Nat.add_zero]
    refine (Nat.add_right_cancel he).trans ?_
    exact sum_congr rfl (fun i _ => congrArg Bool.toNat (hA.sym t i))
  · have es (i : Fin n) : shift A t x y i j = move A t x y i j := by
      simp [shift,move,hj]
    have he := sum_congr (s₁ := univ) rfl (fun i _ => move_cell hne hx hy i j)
    simp only [sum_add_distrib,sum_at] at he
    simp only [col,es]
    exact he

theorem directs (h : Raw d A x y) (hne : x ≠ y) (ho : d y ≤ d x) :
    col A y + 2 ≤ col A x := by
  have hx := h.cols x
  have hy := h.cols y
  simp [hit,hne,Ne.symm hne] at hx hy
  omega

theorem fixed (h : Raw d A x y) (hne : x ≠ y)
    (g : Q8.Sharp.GoodRow A x y t) : Exact d (shift A t x y) := by
  have htx : t ≠ x := by
    rintro rfl
    have hi := g.2.1
    simp [h.diag] at hi
  refine ⟨shift_graph h.toGraph htx g.1, fun j => ?_⟩
  exact Nat.add_right_cancel ((shift_col h.toGraph hne g j).trans (h.cols j))

theorem repair (h : Raw d A x y) (ho : d y ≤ d x) :
    ∃ t B, Exact d B ∧ (x = y → B = A) ∧
      ∀ i j, A i j ≠ B i j →
        (i = t ∧ (j = x ∨ j = y)) ∨ (j = t ∧ (i = x ∨ i = y)) := by
  by_cases he : x = y
  · subst y
    exact ⟨x,A,⟨h.toGraph,fun i => Nat.add_right_cancel (h.cols i)⟩,
      fun _ => rfl,fun _ _ e => (e rfl).elim⟩
  obtain ⟨t,g⟩ := available_row (directs h he ho)
  exact ⟨t,_,fixed h he (t:=t) g,fun e => (he e).elim,fun i j => changes i j⟩

end Undir
