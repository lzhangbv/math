import DirectedKTV.ReducedCount
import DirectedKTV.ReducedKernel

/-! Equations (6.1) and (6.2) with distinct active row and column sizes. -/
noncomputable section
namespace Q8.Reduced
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {A B : State r c}

def denominator (r c : Margin n) (k : ℕ) :=
  (if k = 2 then (4:ℝ) else 24) * ((active r).card.choose k:ℝ) * ((active c).card.choose k:ℝ)

theorem off_diagonal (hne : A ≠ B) :
    Reduced.P A B = (if possible 2 A B then 1 / denominator r c 2 else 0) +
      (if possible 3 A B then 1 / denominator r c 3 else 0) := by
  rw [Reduced.P,Reduced.mass_rate hne,Reduced.mass_rate hne,
    ticket_count,ticket_count,pairs_two,pairs_three]
  push_cast
  have h2 : 2 * (((active r).card.choose 2:ℝ) * ((active c).card.choose 2:ℝ) * 2) =
      denominator r c 2 := by simp only [denominator,↓reduceIte]; ring
  have h3 : 2 * (((active r).card.choose 3:ℝ) * ((active c).card.choose 3:ℝ) * 12) =
      denominator r c 3 := by norm_num [denominator]; ring
  rw [h2,h3]

theorem switch_rate (h : Switch A.val B.val) :
    (Reduced.chain r c).P A B = 1 /
      (4 * ((active r).card.choose 2:ℝ) * ((active c).card.choose 2:ℝ)) := by
  have hne : A ≠ B := fun e => h.ne (congrArg Subtype.val e)
  have hs : possible 2 A B := switch_ticket h
  have ht : ¬possible 3 A B := fun g => (by decide : 2 ≠ 3) (same_size hs g)
  exact (off_diagonal hne).trans (by simp [hs,ht,denominator])

theorem triple_rate (hne : A ≠ B) (ht : possible 3 A B) :
    (Reduced.chain r c).P A B = 1 /
      (24 * ((active r).card.choose 3:ℝ) * ((active c).card.choose 3:ℝ)) := by
  have hs : ¬possible 2 A B := fun g => (by decide : 2 ≠ 3) (same_size g ht)
  exact (off_diagonal hne).trans (by simp [hs,ht,denominator])

theorem triangle_rate (h : Triangle A.val B.val) :
    (Reduced.chain r c).P A B = 1 /
      (24 * ((active r).card.choose 3:ℝ) * ((active c).card.choose 3:ℝ)) :=
  triple_rate (fun e => h.ne (congrArg Subtype.val e)) (triangle_ticket h)
end Q8.Reduced
