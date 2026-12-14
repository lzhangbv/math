import DirectedKTV.CubeEquiv
import DirectedKTV.MomentBase

/-!
# The only accepted moves are single-coordinate reversals

Any change in a block uses all three of its row labels. A proposal
supported on at most three rows therefore cannot affect two blocks.
-/
noncomputable section
namespace Q8.Cube
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {k : ℕ}

theorem block_cases (i : Fin k) (u : Fin (k*3)) (hu : block u = i) :
    u = vertex i 0 ∨ u = vertex i 1 ∨ u = vertex i 2 := by
  have h := vertex_block u
  rw [hu] at h
  generalize slot u = a at h
  fin_cases a <;> simp_all

private theorem outside (x : Fin k → Bool) (i : Fin k) (u v : Fin (k*3))
    (h : ¬(block u = i ∧ block v = i ∧ u ≠ v)) :
    plate x u v = plate (toggle i x) u v := by
  by_cases e : u = v
  · subst v; simp
  by_cases eq : block u = block v
  · have ne : block u ≠ i := fun a => h ⟨a,eq ▸ a,e⟩
    simp [plate,toggle,ne]
  · simp [plate,eq]

theorem flip_triangle (x : Fin k → Bool) (i : Fin k) :
    Triangle (plate x) (plate (toggle i x)) := by
  cases hx : x i
  · refine ⟨vertex i 0,vertex i 2,vertex i 1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try (rw [plate_same]; simp only [toggle_self,hx]; rfl)
    intro u v h
    apply outside
    rintro ⟨hu,hv,hne⟩
    exact h ⟨(block_cases i u hu).imp_right Or.symm,(block_cases i v hv).imp_right Or.symm,hne⟩
  · refine ⟨vertex i 0,vertex i 1,vertex i 2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try (rw [plate_same]; simp only [toggle_self,hx]; rfl)
    intro u v h
    apply outside
    rintro ⟨hu,hv,hne⟩
    exact h ⟨block_cases i u hu,block_cases i v hv,hne⟩

private theorem deleted : ∀ (a b : Bool) (j : Fin 3), a ≠ b →
    ∃ d : Fin 3, tri a j d = true ∧ tri b j d = false := by decide

theorem proposal_flip {l : ℕ} (hl : l ≤ 3) (x y : Fin k → Bool) (hne : y ≠ x)
    (hp : possible l (graphEquiv k x) (graphEquiv k y)) : ∃ i, y = toggle i x := by
  obtain ⟨p,hp⟩ := hp
  have incl (j : Fin k) (hj : y j ≠ x j) (a : Fin 3) :
      vertex j a ∈ p.fst.1.val := by
    rw [row_set]
    obtain ⟨d,ha,hb⟩ := deleted _ _ a (Ne.symm hj)
    exact ⟨vertex j d,(hp.del _ _).mpr (by simp only [graph_val,plate_same,ha,hb,and_self])⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let s : Finset (Fin (k*3)) := {vertex i 0,vertex i 1,vertex i 2}
  have sub : s ⊆ p.fst.1.val := by
    intro u hu
    simp only [s,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact incl i hi _
  have inj : Function.Injective (vertex i) := fun a b h =>
    by simpa only [slot_vertex] using congrArg slot h
  have hc : s.card = 3 := by simp [s,inj.eq_iff]
  have he : s = p.fst.1.val := eq_of_subset_of_card_le sub (by
    rw [hc]
    exact (mem_powersetCard.mp p.fst.1.property).2.le.trans hl)
  refine ⟨i,?_⟩
  funext j
  by_cases e : j = i
  · subst j
    rw [toggle_self]
    cases h : x i <;> cases g : y i <;> simp_all
  · simp only [toggle,ite_eq_right e]
    by_contra hj
    have h := incl j hj 0
    rw [← he] at h
    simp only [s,mem_insert,mem_singleton] at h
    rcases h with h|h|h <;> exact e (by simpa only [block_vertex] using congrArg block h)
end Q8.Cube
