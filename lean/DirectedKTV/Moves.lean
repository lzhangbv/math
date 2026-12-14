import DirectedKTV.Repair

/-! Legal changes of a directed graph, encoded by the cells that change. -/
namespace Q8.Moves
open Q8.Repair
variable {n : ℕ}

def Switch (A B : Table n) : Prop :=
  ∃ i j a b, A i a = true ∧ A i b = false ∧ A j b = true ∧ A j a = false ∧
    B i a = false ∧ B i b = true ∧ B j b = false ∧ B j a = true ∧
    ∀ x y, ¬ ((x = i ∨ x = j) ∧ (y = a ∨ y = b)) → A x y = B x y

def Triangle (A B : Table n) : Prop :=
  ∃ i j k, A i j = true ∧ A j k = true ∧ A k i = true ∧
    A i k = false ∧ A k j = false ∧ A j i = false ∧
    B i j = false ∧ B j k = false ∧ B k i = false ∧
    B i k = true ∧ B k j = true ∧ B j i = true ∧
    ∀ x y, ¬ ((x = i ∨ x = j ∨ x = k) ∧ (y = i ∨ y = j ∨ y = k) ∧ x ≠ y) → A x y = B x y

def Legal (A B : Table n) : Prop := Switch A B ∨ Triangle A B

variable {A B : Table n}

theorem Switch.symm (h : Switch A B) : Switch B A := by
  obtain ⟨i,j,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,he⟩ := h
  refine ⟨i,j,b,a,h₆,h₅,h₈,h₇,h₂,h₁,h₄,h₃,?_⟩
  intro x y hn
  exact (he x y fun hh => hn ⟨hh.1, hh.2.symm⟩).symm

theorem Triangle.symm (h : Triangle A B) : Triangle B A := by
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩ := h
  refine ⟨i,k,j,g₄,g₅,g₆,g₁,g₂,g₃,h₄,h₅,h₆,h₁,h₂,h₃,?_⟩
  intro x y hn
  apply Eq.symm
  apply he
  intro hh
  exact hn ⟨hh.1.imp_right Or.symm, hh.2.1.imp_right Or.symm, hh.2.2⟩

theorem Legal.symm (h : Legal A B) : Legal B A :=
  h.imp Switch.symm Triangle.symm

theorem Switch.ne (h : Switch A B) : A ≠ B := by
  intro heq
  subst B
  obtain ⟨i,j,a,b,h₁,_,_,_,h₅,_⟩ := h
  simp [h₁] at h₅

theorem Triangle.ne (h : Triangle A B) : A ≠ B := by
  intro heq
  subst B
  obtain ⟨i,j,k,h₁,_,_,_,_,_,h₇,_⟩ := h
  simp [h₁] at h₇

end Q8.Moves
