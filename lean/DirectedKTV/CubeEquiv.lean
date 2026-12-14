import DirectedKTV.CubeForced

/-! The entire degree fibre is a Boolean cube. -/
noncomputable section
namespace Q8.Cube
open Q8.Repair Q8.Kernel
open scoped Classical
variable {k : ℕ}

def read (A : Graph k) (i : Fin k) := A.val (vertex i 0) (vertex i 1)

private theorem classify : ∀ (x y z u v w : Bool),
    x.toNat + y.toNat = 1 →
    z.toNat + u.toNat = 1 →
    v.toNat + w.toNat = 1 →
    z.toNat + v.toNat = 1 →
    x.toNat + w.toNat = 1 →
    y = (!x) ∧ z = (!x) ∧ u = x ∧ v = x ∧ w = (!x) := by decide

theorem internal_triangle (A : Graph k) (i : Fin k) (a b : Fin 3) :
    A.val (vertex i a) (vertex i b) = tri (read A i) a b := by
  have r₀ := internal_rows A i 0
  have r₁ := internal_rows A i 1
  have r₂ := internal_rows A i 2
  have c₀ := internal_cols A i 0
  have c₁ := internal_cols A i 1
  simp only [part,A.property.diag,Bool.toNat_false,zero_add,add_zero] at r₀ r₁ r₂ c₀ c₁
  obtain ⟨hy,hz,hu,hv,hw⟩ := classify _ _ _ _ _ _ r₀ r₁ r₂ c₀ c₁
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,read,A.property.diag,hy,hz,hu,hv,hw] <;> rfl

theorem read_plate (x : Fin k → Bool) : read ⟨plate x,plate_exact x⟩ = x := by
  funext i
  unfold read
  change plate x (vertex i 0) (vertex i 1) = x i
  rw [plate_same]
  rfl

theorem plate_read (A : Graph k) : plate (read A) = A.val := by
  funext u v
  by_cases e : block u = block v
  · have he := internal_triangle A (block u) (slot u) (slot v)
    have h : vertex (block u) (slot v) = v := by rw [e,vertex_block]
    rw [vertex_block,h] at he
    simpa only [plate,ite_eq_left e] using he.symm
  · rw [forced A u v e]
    simp [base,plate,e]

def graphEquiv (k : ℕ) : (Fin k → Bool) ≃ Graph k where
  toFun x := ⟨plate x,plate_exact x⟩
  invFun := read
  left_inv := read_plate
  right_inv A := Subtype.ext (plate_read A)

@[simp] theorem graph_val (x : Fin k → Bool) : (graphEquiv k x).val = plate x := rfl

theorem num_states (k : ℕ) : Fintype.card (Graph k) = 2^k := by
  rw [← Fintype.card_congr (graphEquiv k)]
  simp

end Q8.Cube
