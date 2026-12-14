import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

/-!
# Local two-sided repair for the directed switch chain

Binary matrices have zero diagonal. All margins and the Hamming metric are actual
finite sums. A raw table has a column excess at x and a shortage at y. We use
an additive equation in ℕ so the shortage cannot be truncated by subtraction.
-/
namespace Q8.Repair

variable {n : ℕ}
abbrev Table (n : ℕ) := Fin n → Fin n → Bool
abbrev Margin (n : ℕ) := Fin n → ℕ

def row (A : Table n) (i : Fin n) := ∑ j, (A i j).toNat
def col (A : Table n) (j : Fin n) := ∑ i, (A i j).toNat

def hit (x j : Fin n) := if j = x then 1 else 0

theorem sum_at (x : Fin n) (a : ℕ) :
    (∑ j : Fin n, if j = x then a else 0) = a := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

@[simp] theorem sum_hit (x : Fin n) : (∑ j, hit x j) = 1 :=
  sum_at x 1

structure Exact (r c : Margin n) (A : Table n) : Prop where
  diag : ∀ i, A i i = false
  rows : ∀ i, row A i = r i
  cols : ∀ j, col A j = c j

structure Raw (r c : Margin n) (A : Table n) (x y : Fin n) : Prop where
  diag : ∀ i, A i i = false
  rows : ∀ i, row A i = r i
  cols : ∀ j, col A j + hit y j = c j + hit x j

def mismatch (a b : Bool) : ℕ := if a = b then 0 else 1
def ham (A B : Table n) := ∑ i, ∑ j, mismatch (A i j) (B i j)

@[simp] theorem ham_self (A : Table n) : ham A A = 0 := by
  simp [ham, mismatch]

theorem ham_symm (A B : Table n) : ham A B = ham B A := by
  simp only [ham, mismatch, eq_comm (a := A _ _)]

theorem ham_tri (A B C : Table n) : ham A C ≤ ham A B + ham B C := by
  unfold ham
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  cases A i j <;> cases B i j <;> cases C i j <;> decide

variable {r c : Margin n} {A : Table n} {x y : Fin n}

/-- A difference of two in actual column sums guarantees a suitable row
even after excluding the one row that cannot receive a one in column y. -/
theorem available_row (h : col A y + 2 ≤ col A x) :
    ∃ t, t ≠ y ∧ A t x = true ∧ A t y = false := by
  by_contra hn
  have hle : ∀ i, (A i x).toNat ≤ (A i y).toNat + hit y i := by
    intro i
    by_cases hi : i = y
    · subst i
      simp [hit]
      cases A y x <;> cases A y y <;> decide
    · cases hx : A i x <;> cases hy : A i y
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact (hn ⟨i, hi, hx, hy⟩).elim
      · exact Nat.le_add_right _ _
  have bound : col A x ≤ col A y + 1 := by
    unfold col
    calc
      _ ≤ ∑ i, ((A i y).toNat + hit y i) := Finset.sum_le_sum fun i _ => hle i
      _ = _ := by rw [Finset.sum_add_distrib, sum_hit]
  omega

def move (A : Table n) (t x y : Fin n) : Table n :=
  fun i j => if i = t then
    (if j = x then false else if j = y then true else A i j)
    else A i j

theorem move_cell {t : Fin n} (hne : x ≠ y)
    (hx : A t x = true) (hy : A t y = false) (i j : Fin n) :
    (move A t x y i j).toNat + (if i = t then hit x j else 0) =
    (A i j).toNat + (if i = t then hit y j else 0) := by
  by_cases hi : i = t
  · subst i
    by_cases jx : j = x
    · subst j
      simp [move, hit, hx, hne]
    · by_cases jy : j = y
      · subst j
        simp [move, hit, hy, jx]
      · simp [move, hit, jx, jy]
  · simp [move, hi]

theorem move_ham {t : Fin n} (hne : x ≠ y)
    (hx : A t x = true) (hy : A t y = false) : ham (move A t x y) A = 2 := by
  have per (i j : Fin n) :
      mismatch (move A t x y i j) (A i j) =
      (if i = t then hit x j + hit y j else 0) := by
    by_cases hi : i = t
    · subst i
      by_cases jx : j = x
      · subst j
        simp [move, hit, mismatch, hx, hne]
      · by_cases jy : j = y
        · subst j
          simp [move, hit, mismatch, hy, jx]
        · simp [move, hit, mismatch, jx, jy]
    · simp [move, hi, mismatch]
  simp only [ham, per, Finset.sum_ite_irrel, Finset.sum_add_distrib, sum_hit, Finset.sum_const_zero]
  exact sum_at t 2

/-- One transfer changes exactly two cells and produces a realization. -/
theorem one_transfer (h : Raw r c A x y) (hne : x ≠ y) (horder : c y ≤ c x) :
    ∃ B, Exact r c B ∧ ham B A = 2 := by
  have diff : col A y + 2 ≤ col A x := by
    have cx := h.cols x
    have cy := h.cols y
    simp [hit, hne, Ne.symm hne] at cx cy
    omega
  obtain ⟨t, ht, hx, hy⟩ := available_row diff
  refine ⟨move A t x y, ⟨?_, ?_, ?_⟩, move_ham hne hx hy⟩
  · intro i
    by_cases hi : i = t
    · subst i
      simp [move, ht, h.diag]
    · simp [move, hi, h.diag]
  · intro i
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun j _ => move_cell hne hx hy i j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, sum_hit] at he
    exact (Nat.add_right_cancel he).trans (h.rows i)
  · intro j
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => move_cell hne hx hy i j)
    simp only [Finset.sum_add_distrib, sum_at] at he
    exact Nat.add_right_cancel (he.trans (h.cols j))

/-- Coincident column labels are already balanced, including both endpoints. -/
theorem repair (h : Raw r c A x y) (horder : c y ≤ c x) :
    ∃ B, Exact r c B ∧ ham B A ≤ 2 ∧ (x = y → B = A) := by
  by_cases he : x = y
  · subst y
    exact ⟨A, ⟨h.diag, h.rows, fun j => Nat.add_right_cancel (h.cols j)⟩,
      by simp, fun _ => rfl⟩
  · obtain ⟨B, hb, hd⟩ := one_transfer h he horder
    exact ⟨B, hb, hd.le, fun hy => (he hy).elim⟩

/-- Off the difference set, the raw table keeps the common entry. -/
def Compatible (X Y Z : Table n) : Prop := ∀ i j, X i j = Y i j → Z i j = X i j

/-- Complement the raw table on the difference set. -/
def companion (X Y Z : Table n) : Table n :=
  fun i j => if X i j = Y i j then Z i j else !(Z i j)

variable {X Y Z : Table n}

/-- The bitwise companion satisfies the integer equation Z + L = X + Y. -/
theorem companion_cell (hc : Compatible X Y Z) (i j : Fin n) :
    (Z i j).toNat + (companion X Y Z i j).toNat =
    (X i j).toNat + (Y i j).toNat := by
  unfold companion
  have h := hc i j
  cases hx : X i j <;> cases hy : Y i j <;> cases hz : Z i j <;>
    simp_all

theorem companion_ham (X Y A B : Table n) :
    ham (companion X Y A) (companion X Y B) = ham A B := by
  unfold ham
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold companion
  split
  · rfl
  · cases A i j <;> cases B i j <;> rfl

/-- The companion has the opposite excess and shortage. -/
theorem companion_raw (hX : Exact r c X) (hY : Exact r c Y)
    (hz : Raw r c Z x y) (hc : Compatible X Y Z) :
    Raw r c (companion X Y Z) y x := by
  constructor
  · intro i
    simp [companion, hX.diag, hY.diag, hz.diag]
  · intro i
    have hs : row Z i + row (companion X Y Z) i = row X i + row Y i := by
      unfold row
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => companion_cell hc i j
    rw [hz.rows, hX.rows, hY.rows] at hs
    exact Nat.add_left_cancel hs
  · intro j
    have hs : col Z j + col (companion X Y Z) j = col X j + col Y j := by
      unfold col
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => companion_cell hc i j
    rw [hX.cols, hY.cols] at hs
    have ht := hz.cols j
    omega

/-- Local two-sided repair at an interface edge. The raw input at its plus
corner is Z, at the minus corner V. The next plus corner Z' lies in the
same square. The grid construction supplies the two raw distance hypotheses.
Both endpoint repairs are identities when the two column labels coincide. -/
theorem two_sided_repair {V Z' : Table n} {a b x' y' : Fin n}
    (hX : Exact r c X) (hY : Exact r c Y)
    (hz : Raw r c Z x y) (hv : Raw r c V a b) (hz' : Raw r c Z' x' y')
    (hc : Compatible X Y Z) (hcV : Compatible X Y V)
    (hplus : c y ≤ c x) (hminus : c a ≤ c b) (hplus' : c y' ≤ c x')
    (hedge : ham V Z ≤ 2) (hsquare : ham Z Z' ≤ 4) :
    Raw r c (companion X Y Z) y x ∧
    ∃ B W B', Exact r c B ∧ Exact r c W ∧ Exact r c B' ∧
      ham B Z ≤ 2 ∧ ham W (companion X Y V) ≤ 2 ∧ ham B' Z' ≤ 2 ∧
      ham W (companion X Y Z) ≤ 4 ∧ ham B B' ≤ 8 ∧
      (x = y → B = Z) ∧ (x' = y' → B' = Z') := by
  obtain ⟨B, hB, db, hb⟩ := repair hz hplus
  obtain ⟨W, hW, dw, _⟩ := repair (companion_raw hX hY hv hcV) hminus
  obtain ⟨B', hB', db', hb'⟩ := repair hz' hplus'
  refine ⟨companion_raw hX hY hz hc, B, W, B', hB, hW, hB', db, dw, db', ?_, ?_, hb, hb'⟩
  · have h := ham_tri W (companion X Y V) (companion X Y Z)
    rw [companion_ham] at h
    omega
  · have h₁ := ham_tri B Z B'
    have h₂ := ham_tri Z Z' B'
    rw [ham_symm Z' B'] at h₂
    omega

/-- The starting mask for an original connector traversing U. -/
theorem connector_mask {B U Z : Table n} (h : ham U B ≤ 8) (hb : ham B Z ≤ 2) :
    ham U Z ≤ 10 := by
  have htri := ham_tri U B Z
  omega

end Q8.Repair
