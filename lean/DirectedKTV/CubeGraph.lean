import DirectedKTV.ReducedRates
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# An ordered sequence of forced directed triangles

Every arrow between distinct blocks points towards the later block. The
given margins force these arrows, by equality in a weighted degree sum.
Within each block there is then one incoming and one outgoing arc per vertex.
-/
noncomputable section
namespace Q8.Cube
open Q8.Repair Q8.Kernel Finset
open scoped Classical
variable {k : ℕ}

def vertex (i : Fin k) (a : Fin 3) : Fin (k*3) := finProdFinEquiv (i,a)
def block (u : Fin (k*3)) : Fin k := (finProdFinEquiv.symm u).1
def slot (u : Fin (k*3)) : Fin 3 := (finProdFinEquiv.symm u).2

@[simp] theorem block_vertex (i : Fin k) (a : Fin 3) : block (vertex i a) = i := by
  unfold block vertex
  rw [Equiv.symm_apply_apply]
@[simp] theorem slot_vertex (i : Fin k) (a : Fin 3) : slot (vertex i a) = a := by
  unfold slot vertex
  rw [Equiv.symm_apply_apply]
@[simp] theorem vertex_block (u : Fin (k*3)) : vertex (block u) (slot u) = u :=
  finProdFinEquiv.apply_symm_apply u

def tri (b : Bool) (a d : Fin 3) : Bool :=
  if a = d then false else if (a.val+1)%3 = d.val then b else !b

theorem tri_row : ∀ (b : Bool) (a : Fin 3),
    (tri b a 0).toNat + (tri b a 1).toNat + (tri b a 2).toNat = 1 := by decide
theorem tri_col : ∀ (b : Bool) (a : Fin 3),
    (tri b 0 a).toNat + (tri b 1 a).toNat + (tri b 2 a).toNat = 1 := by decide

def plate (x : Fin k → Bool) (u v : Fin (k*3)) : Bool :=
  if block u = block v then tri (x (block u)) (slot u) (slot v)
  else decide (block u < block v)

@[simp] theorem plate_same (x : Fin k → Bool) (i : Fin k) (a b : Fin 3) :
    plate x (vertex i a) (vertex i b) = tri (x i) a b := by
  simp [plate]
theorem plate_diff (x : Fin k → Bool) (i j : Fin k) (h : i ≠ j) (a b : Fin 3) :
    plate x (vertex i a) (vertex j b) = decide (i < j) := by
  simp [plate,h]
@[simp] theorem plate_diag (x : Fin k → Bool) (u : Fin (k*3)) :
    plate x u u = false := by simp [plate,tri]

def base (k : ℕ) : Table (k*3) := plate (fun _ => false)
def outs (k : ℕ) : Margin (k*3) := row (base k)
def ins (k : ℕ) : Margin (k*3) := col (base k)
abbrev Graph (k : ℕ) := State (outs k) (ins k)

def part (f : Fin (k*3) → Bool) (i : Fin k) : ℕ :=
  (f (vertex i 0)).toNat + (f (vertex i 1)).toNat + (f (vertex i 2)).toNat

theorem split_sum (f : Fin (k*3) → Bool) :
    (∑ j, (f j).toNat) = ∑ i, part f i := by
  rw [← (finProdFinEquiv (m:=k) (n:=3)).sum_comp (fun j => (f j).toNat),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,part,vertex]

theorem part_eq (f g : Fin (k*3) → Bool) (i : Fin k)
    (h : ∀ j : Fin k, j ≠ i → ∀ a, f (vertex j a) = g (vertex j a)) :
    ((∑ j, (f j).toNat) = ∑ j, (g j).toNat) ↔ part f i = part g i := by
  have e : ∑ j ∈ univ.erase i, part f j = ∑ j ∈ univ.erase i, part g j := by
    apply sum_congr rfl
    intro j hj
    simp only [part,h j (mem_erase.mp hj).1]
  rw [split_sum,split_sum,← add_sum_erase _ (part f) (mem_univ i),
    ← add_sum_erase _ (part g) (mem_univ i),e,Nat.add_right_cancel_iff]

theorem plate_exact (x : Fin k → Bool) : Exact (outs k) (ins k) (plate x) := by
  refine ⟨plate_diag x,?_,?_⟩
  · intro u
    rw [← vertex_block u]
    unfold outs row base
    apply (part_eq _ _ (block u) ?_).mpr
    · simp only [part,plate_same,tri_row]
    · intro j h a
      simp only [plate_diff _ _ _ (Ne.symm h)]
  · intro v
    rw [← vertex_block v]
    unfold ins col base
    apply (part_eq _ _ (block v) ?_).mpr
    · simp only [part,plate_same,tri_col]
    · intro j h a
      simp only [plate_diff _ _ _ h]

theorem all_active (k : ℕ) :
    Reduced.active (outs k) = univ ∧ Reduced.active (ins k) = univ := by
  constructor
  · apply eq_univ_of_forall
    intro u
    rw [← vertex_block u]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold outs row base
    rw [split_sum,← add_sum_erase _ _ (mem_univ (block u))]
    simp only [part,plate_same,tri_row]
    omega
  · apply eq_univ_of_forall
    intro v
    rw [← vertex_block v]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    unfold ins col base
    rw [split_sum,← add_sum_erase _ _ (mem_univ (block v))]
    simp only [part,plate_same,tri_col]
    omega

end Q8.Cube
