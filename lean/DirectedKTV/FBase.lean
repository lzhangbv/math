import DirectedKTV.TightMix

/-! Two specified row pairs in the corrected incidence coloring. -/
noncomputable section
namespace Q8.Weighted
open Repair Kernel Incidence Orbit Assemble Partition Sharp Tight Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

def deg (t : Index r c) (i : Fin n) : ℕ :=
  Fintype.card (D (H t.fst) (.inl i)) / 2

def cost (t : Index r c) (i : Fin n) : ℝ := (deg t i : ℝ)⁻¹

def fw (t : Index r c) (d : Arc n) : ℝ := ∑ i ∈ range d.p, cost t (d.u i)
def bw (t : Index r c) (d : Arc n) : ℝ := ∑ j ∈ range d.q, cost t (d.v j)
def mass (t : Index r c) (D : List (Arc n)) : ℝ :=
  (D.map (fun d => fw t d + bw t d)).sum

def mult (t : Index r c) (b : Box n) : ℝ :=
  (deg t (b.1 0) : ℝ) * (deg t (b.1 1) : ℝ)

structure Pins (t : Index r c) (b : Box n) : Prop where
  ha : H t.fst (b.1 0) (b.2 0) = true
  hb : H t.fst (b.1 1) (b.2 2) = true
  first : atCell t (.inl (b.1 0)) (b.2 0) = b.2 1
  second : atCell t (.inl (b.1 1)) (b.2 2) = b.2 3
  sep : (b.1 0,b.2 0) ≠ (b.1 1,b.2 2)
  sep' : (b.1 0,b.2 0) ≠ (b.1 1,b.2 3)

def tag (t : Index r c) (x y : State r c) (b : Box n) :=
  Moves.Legal x.val y.val ∧ Pins t b ∧ ∃ a, Valid5 a x y t ∧ a.b = b

end Q8.Weighted
