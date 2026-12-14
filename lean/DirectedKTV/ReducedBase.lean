import DirectedKTV.Unified

/-! # The reduced row and column shores in the original directed kernel

Zero-outdegree row copies and zero-indegree column copies are absent from
the proposal sets. Their entries remain identically zero in each state. -/
noncomputable section
namespace Q8.Reduced
open Q8.Repair Q8.Kernel Q8.Unified Finset
open scoped Classical
variable {n k : ℕ} {r c : Margin n}

def active (r : Margin n) : Finset (Fin n) :=
  univ.filter fun i => r i ≠ 0

def Eligible (p : Ticket n k) (r c : Margin n) : Prop :=
  p.fst.1.val ⊆ active r ∧ p.fst.2.val ⊆ active c

def activeTickets (k : ℕ) (r c : Margin n) : Finset (Ticket n k) :=
  univ.filter (fun p => Eligible p r c)

def hits (k : ℕ) (A B : State r c) : Finset (Ticket n k) :=
  (activeTickets k r c).filter (fun p => run p A = B)

def mass (k : ℕ) (A B : State r c) : ℝ :=
  if (activeTickets k r c).card = 0 then (if A = B then 1/2 else 0)
  else ((hits k A B).card : ℝ) / (2 * ((activeTickets k r c).card : ℝ))

def P (A B : State r c) := mass 2 A B + mass 3 A B
end Q8.Reduced
