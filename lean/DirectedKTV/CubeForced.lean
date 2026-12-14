import DirectedKTV.CubeGraph

/-! Saturation of the weighted degree sum forces all inter-block arcs. -/
noncomputable section
namespace Q8.Cube
open Q8.Repair Q8.Kernel Finset
open scoped Classical
variable {k : ℕ}

private def weight (u : Fin (k*3)) := (block u).val

private def score (A B : Table (k*3)) (u v : Fin (k*3)) :=
  weight v * (A u v).toNat + weight u * (B u v).toNat

private theorem score_sum (A B : Table (k*3)) :
    (∑ u, ∑ v, score A B u v) =
      (∑ v, weight v * col A v) + (∑ u, weight u * row B u) := by
  simp only [score, sum_add_distrib, col, row, mul_sum]
  rw [sum_comm (f:=fun u v => weight v * (A u v).toNat)]

private theorem score_le (A : Table (k*3)) (u v : Fin (k*3)) :
    score A (base k) u v ≤ score (base k) A u v := by
  rcases lt_trichotomy (block u) (block v) with h | h | h
  · have bit : base k u v = true := by simp [base,plate,ne_of_lt h,h]
    have hw : weight u < weight v := h
    cases e : A u v <;> simp [score,bit,e,hw.le]
  · have hw : weight u = weight v := congrArg Fin.val h
    simp [score,hw,add_comm]
  · have bit : base k u v = false := by
      simp [base,plate,ne_of_gt h,not_lt_of_ge h.le]
    have hw : weight v < weight u := h
    cases e : A u v <;> simp [score,bit,e,hw.le]

theorem forced (A : Graph k) (u v : Fin (k*3)) (hd : block u ≠ block v) :
    A.val u v = base k u v := by
  have h : (∑ i, ∑ j, score A.val (base k) i j) =
      (∑ i, ∑ j, score (base k) A.val i j) := by
    rw [score_sum,score_sum]
    simp only [A.property.rows,A.property.cols,outs,ins]
  have h₁ := (sum_eq_sum_iff_of_le (s:=univ)
    (fun i _ => sum_le_sum (s:=univ) fun j _ => score_le A.val i j)).mp h u (mem_univ _)
  have h₂ := (sum_eq_sum_iff_of_le (s:=univ)
    (fun j _ => score_le A.val u j)).mp h₁ v (mem_univ _)
  have hw : weight u ≠ weight v := fun e => hd (Fin.ext e)
  cases e : A.val u v <;> cases f : base k u v <;>
    simp [score,e,f,hw,Ne.symm hw] at h₂ ⊢

theorem internal_rows (A : Graph k) (i : Fin k) (a : Fin 3) :
    part (A.val (vertex i a)) i = 1 := by
  have h := A.property.rows (vertex i a)
  unfold outs row at h
  have g : ∀ j : Fin k, j ≠ i → ∀ b,
      A.val (vertex i a) (vertex j b) = base k (vertex i a) (vertex j b) := by
    intro j hj b
    exact forced A _ _ (by simp [Ne.symm hj])
  have e := (part_eq _ _ i g).mp h
  simpa only [part,base,plate_same,tri_row] using e

theorem internal_cols (A : Graph k) (i : Fin k) (b : Fin 3) :
    part (fun u => A.val u (vertex i b)) i = 1 := by
  have h := A.property.cols (vertex i b)
  unfold ins col at h
  have g : ∀ j : Fin k, j ≠ i → ∀ a,
      A.val (vertex j a) (vertex i b) = base k (vertex j a) (vertex i b) := by
    intro j hj a
    exact forced A _ _ (by simp [hj])
  have e := (part_eq _ _ i g).mp h
  simpa only [part,base,plate_same,tri_col] using e

end Q8.Cube
