import DirectedKTV.Mixing
import DirectedKTV.Moves
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

/-!
# Directed switch kernel

The off-diagonal probabilities are specified directly by the move relation.
Each switch has mass 2/(4 (n)₄), and each induced triangle reversal has mass
1/(4 choose(n,3)). We bound the total mass using distinct proposal witnesses
for each transition, then put all remaining probability on the diagonal.
-/
noncomputable section
namespace Q8.Kernel
open Q8.Repair Q8.Moves DirectedMix Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

instance exactDec (r c : Margin n) (A : Table n) : Decidable (Exact r c A) :=
  Classical.propDecidable _

abbrev State (r c : Margin n) := {A : Table n // Exact r c A}

abbrev Quad (n : ℕ) := Fin 4 ↪ Fin n

def quads (n : ℕ) := (univ : Finset (Quad n))
def triples (n : ℕ) := powersetCard 3 (univ : Finset (Fin n))

theorem nquads (n : ℕ) : (quads n).card = n.descFactorial 4 := by
  simp [quads, Quad, Fintype.card_embedding_eq]

theorem ntriples (n : ℕ) : (triples n).card = n.choose 3 := by
  simp [triples, card_powersetCard]

def quad (i j a b : Fin n) (ij : i ≠ j) (ia : i ≠ a) (ib : i ≠ b)
    (ja : j ≠ a) (jb : j ≠ b) (ab : a ≠ b) : Quad n :=
  ⟨![i,j,a,b], by
    intro u v
    fin_cases u <;> fin_cases v <;>
      simp [ij, ia, ib, ja, jb, ab, ij.symm, ia.symm, ib.symm, ja.symm, jb.symm, ab.symm]⟩

def rectFlip (A : Table n) (q : Quad n) : Table n :=
  fun x y => if (x = q 0 ∨ x = q 1) ∧ (y = q 2 ∨ y = q 3) then !(A x y) else A x y

def triFlip (A : Table n) (s : Finset (Fin n)) : Table n :=
  fun x y => if x ∈ s ∧ y ∈ s ∧ x ≠ y then !(A x y) else A x y

/-- Each legal switch has two distinct ordered proposals under the common
rectangle flip. Validity of both matrices rules out diagonal entries. -/
theorem switch_witness {A B : State r c} (h : Switch A.val B.val) :
    2 ≤ ((quads n).filter fun q => rectFlip A.val q = B.val).card := by
  obtain ⟨i,j,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,he⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [h₁] at h₄
  have ia : i ≠ a := by rintro rfl; simp [A.property.diag] at h₁
  have ib : i ≠ b := by rintro rfl; simp [B.property.diag] at h₆
  have ja : j ≠ a := by rintro rfl; simp [B.property.diag] at h₈
  have jb : j ≠ b := by rintro rfl; simp [A.property.diag] at h₃
  have ab : a ≠ b := by rintro rfl; simp [h₁] at h₂
  let p := quad i j a b ij ia ib ja jb ab
  let q := quad j i b a ij.symm jb ja ib ia ab.symm
  have hp : rectFlip A.val p = B.val := by
    funext x y
    change (if (x = i ∨ x = j) ∧ (y = a ∨ y = b) then !(A.val x y) else A.val x y) = _
    split
    · rename_i hxy
      rcases hxy with ⟨rfl | rfl, rfl | rfl⟩ <;> simp_all
    · exact he x y ‹_›
  have hq : rectFlip A.val q = B.val := by
    rw [← hp]
    funext x y
    change (if (x = j ∨ x = i) ∧ (y = b ∨ y = a) then !(A.val x y) else A.val x y) =
      (if (x = i ∨ x = j) ∧ (y = a ∨ y = b) then !(A.val x y) else A.val x y)
    simp only [or_comm]
  apply one_lt_card.mpr
  refine ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩, q, mem_filter.mpr ⟨mem_univ _, hq⟩, ?_⟩
  intro hpq
  exact ij (congrArg (fun u : Quad n => u 0) hpq)

/-- One unordered triple witnesses a triangle reversal. -/
theorem triangle_witness {A B : State r c} (h : Triangle A.val B.val) :
    1 ≤ ((triples n).filter fun s => triFlip A.val s = B.val).card := by
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at h₁
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at h₂
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at h₃
  apply card_pos.mpr
  refine ⟨{i,j,k}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩⟩
  · simp [ij, jk, ki.symm]
  · funext x y
    simp only [triFlip, mem_insert, mem_singleton]
    split
    · rename_i hxy
      rcases hxy with ⟨rfl | rfl | rfl, rfl | rfl | rfl, hne⟩ <;> simp_all
    · exact he x y ‹_›

theorem total_witnesses {α : Type} (s : Finset α) (f : α → Table n) :
    (∑ B : State r c, (s.filter fun p => f p = B.val).card) ≤ s.card := by
  have turn (B : State r c) : (s.filter fun p => f p = B.val).card =
      ∑ p ∈ s, if f p = B.val then (1 : ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
  simp_rw [turn]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ ∈ s, 1 := by
      apply sum_le_sum
      intro p _
      rw [sum_boole, Nat.cast_id]
      apply card_le_one.mpr
      intro B hB C hC
      exact Subtype.ext ((mem_filter.mp hB).2.symm.trans (mem_filter.mp hC).2)
    _ = _ := by simp

def switchCount (A B : State r c) : ℕ := if Switch A.val B.val then 2 else 0
def triangleCount (A B : State r c) : ℕ := if Triangle A.val B.val then 1 else 0

theorem sum_switchCount (A : State r c) : (∑ B, switchCount A B) ≤ n.descFactorial 4 := by
  rw [← nquads]
  apply le_trans _ (total_witnesses (r:=r) (c:=c) (quads n) (rectFlip A.val))
  apply sum_le_sum
  intro B _
  unfold switchCount
  split
  · exact switch_witness (A:=A) (B:=B) ‹_›
  · exact Nat.zero_le _

theorem sum_triangleCount (A : State r c) : (∑ B, triangleCount A B) ≤ n.choose 3 := by
  rw [← ntriples]
  apply le_trans _ (total_witnesses (r:=r) (c:=c) (triples n) (triFlip A.val))
  apply sum_le_sum
  intro B _
  unfold triangleCount
  split
  · exact triangle_witness (A:=A) (B:=B) ‹_›
  · exact Nat.zero_le _

theorem exclusive {A B : State r c} (hs : Switch A.val B.val) (ht : Triangle A.val B.val) :
    False := by
  obtain ⟨x,y,a,b,_,_,_,_,_,_,_,_,he⟩ := hs
  obtain ⟨i,j,k,h₁,h₂,h₃,_,_,_,g₁,g₂,g₃,_⟩ := ht
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at h₁
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at h₂
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at h₃
  have changed (p q : Fin n) (ht : A.val p q = true) (hf : B.val p q = false) :
      p = x ∨ p = y := by
    by_contra hn
    have heq := he p q fun h => hn h.1
    simp [ht, hf] at heq
  rcases changed i j h₁ g₁ with e | e <;>
    rcases changed j k h₂ g₂ with f | f <;>
    rcases changed k i h₃ g₃ with g | g <;> simp_all

theorem quarter {S : Type} [Fintype S] {k : ℕ} {f : S → ℕ}
    (h : (∑ y, f y) ≤ k) :
    (∑ y, (f y : ℝ) / (4 * (k : ℝ))) ≤ 1/4 := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum]
  simp only [← div_eq_mul_inv]
  by_cases hk : k = 0
  · simp [hk]
  · have h' : ((∑ y, f y : ℕ) : ℝ) ≤ k := by exact_mod_cast h
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * k)]
    linarith

def off (A B : State r c) : ℝ :=
  (switchCount A B : ℝ) / (4 * (n.descFactorial 4 : ℝ)) +
  (triangleCount A B : ℝ) / (4 * (n.choose 3 : ℝ))

theorem off_symm (A B : State r c) : off A B = off B A := by
  have hs : Switch A.val B.val ↔ Switch B.val A.val := ⟨Switch.symm, Switch.symm⟩
  have ht : Triangle A.val B.val ↔ Triangle B.val A.val := ⟨Triangle.symm, Triangle.symm⟩
  simp only [off, switchCount, triangleCount, hs, ht]

theorem off_self (A : State r c) : off A A = 0 := by
  have hs : ¬ Switch A.val A.val := fun h => h.ne rfl
  have ht : ¬ Triangle A.val A.val := fun h => h.ne rfl
  simp [off, switchCount, triangleCount, hs, ht]

theorem off_half (A : State r c) : (∑ B, off A B) ≤ 1/2 := by
  unfold off
  rw [sum_add_distrib]
  apply (add_le_add (quarter (sum_switchCount A)) (quarter (sum_triangleCount A))).trans
  norm_num

def P (A B : State r c) : ℝ :=
  off A B + if B = A then (1 - ∑ C, off A C) else 0

theorem P_symm (A B : State r c) : P A B = P B A := by
  by_cases h : B = A
  · subst B
    rfl
  · simp [P, h, Ne.symm h, off_symm A B]

theorem P_row (A : State r c) : (∑ B, P A B) = 1 := by
  unfold P
  rw [sum_add_distrib, sum_ite_eq']
  simp

theorem P_nn (A B : State r c) : 0 ≤ P A B := by
  apply add_nonneg
  · unfold off
    positivity
  · split
    · linarith [off_half A]
    · exact le_rfl

theorem P_hold (A : State r c) : 1 ≤ 2 * P A A := by
  simp only [P, off_self, ↓reduceIte, zero_add]
  linarith [off_half A]

def chain (r c : Margin n) : Chain (State r c) :=
  ⟨P, P_symm, P_row, P_nn, P_hold⟩

variable {A B : State r c}

theorem switch_rate (h : Switch A.val B.val) :
    (chain r c).P A B = 2 / (4 * (n.descFactorial 4 : ℝ)) := by
  have hba : B ≠ A := fun he => h.ne (congrArg Subtype.val he.symm)
  have ht : ¬ Triangle A.val B.val := fun ht => exclusive (A:=A) (B:=B) h ht
  simp [chain, P, off, switchCount, triangleCount, h, ht, hba]

theorem triangle_rate (h : Triangle A.val B.val) :
    (chain r c).P A B = 1 / (4 * (n.choose 3 : ℝ)) := by
  have hba : B ≠ A := fun he => h.ne (congrArg Subtype.val he.symm)
  have hs : ¬ Switch A.val B.val := fun hs => exclusive (A:=A) (B:=B) hs h
  simp [chain, P, off, switchCount, triangleCount, h, hs, hba]

theorem no_other_rate (hne : A ≠ B) (h : ¬ Legal A.val B.val) :
    (chain r c).P A B = 0 := by
  have hs : ¬ Switch A.val B.val := fun hs => h (Or.inl hs)
  have ht : ¬ Triangle A.val B.val := fun ht => h (Or.inr ht)
  simp [chain, P, off, switchCount, triangleCount, hs, ht, Ne.symm hne]

/-- Each required move has probability at least 1/(2 n⁴).
Availability itself ensures the relevant denominator is positive. -/
theorem cap (h : Legal A.val B.val) :
    1 ≤ 2 * ((n^2 : ℕ) : ℝ)^2 * (chain r c).P A B := by
  rw [Nat.cast_pow, ← pow_mul]
  rcases h with hs | ht
  · have hcount := (switch_witness (A:=A) (B:=B) hs).trans (card_filter_le _ _)
    rw [nquads] at hcount
    have hp : 0 < (n.descFactorial 4 : ℝ) := by
      exact_mod_cast (by omega : 0 < n.descFactorial 4)
    have hlt : (n.descFactorial 4 : ℝ) ≤ (n : ℝ)^4 := by
      exact_mod_cast Nat.descFactorial_le_pow n 4
    rw [switch_rate hs, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    change 1 * (4 * (n.descFactorial 4 : ℝ)) ≤ 2 * (n:ℝ)^4 * 2
    linarith
  · have hcount := (triangle_witness (A:=A) (B:=B) ht).trans (card_filter_le _ _)
    rw [ntriples] at hcount
    have hp : 0 < (n.choose 3 : ℝ) := by
      exact_mod_cast (by omega : 0 < n.choose 3)
    have hn : 3 ≤ n := by
      exact Nat.descFactorial_pos.mp (lt_of_lt_of_le hcount (Nat.choose_le_descFactorial n 3))
    have hlt : 2 * (n.choose 3 : ℝ) ≤ (n : ℝ)^4 := by
      have hl : 2 * n.choose 3 ≤ n * n^3 :=
        Nat.mul_le_mul (by omega) (Nat.choose_le_pow n 3)
      rw [mul_comm n, ← pow_succ] at hl
      exact_mod_cast hl
    rw [triangle_rate ht, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    norm_num
    linarith
end Q8.Kernel
