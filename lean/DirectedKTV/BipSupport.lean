import DirectedKTV.BipKernel

/-! No forbidden cells in the original bipartite rectangle. -/
noncomputable section
namespace Q8.Bip
open Q8.Repair Q8.Kernel Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} (s : Shores r c)

abbrev RectTable := ↥s.U → ↥s.V → Bool

structure Margins (T : RectTable s) : Prop where
  rows : ∀ i, (∑ j, (T i j).toNat) = r i
  cols : ∀ j, (∑ i, (T i j).toNat) = c j

abbrev RectState := {T : RectTable s // Margins s T}

private theorem sum_support (d : Finset (Fin n)) (f : Fin n → ℕ)
    (h : ∀ i, i ∉ d → f i = 0) : (∑ i : ↥d, f i.val) = ∑ i, f i := by
  change (∑ i ∈ d.attach, f i.val) = _
  rw [sum_attach]
  exact sum_subset (subset_univ _) (fun i _ hi => h i hi)

def project (A : State r c) : RectState s := by
  refine ⟨fun i j => A.val i j,?_,?_⟩
  · intro i
    refine (sum_support s.V (fun j => (A.val i j).toNat) ?_).trans (A.property.rows i)
    intro j hj
    rw [outside_col s A j hj]
    rfl
  · intro j
    refine (sum_support s.U (fun i => (A.val i j).toNat) ?_).trans (A.property.cols j)
    intro i hi
    rw [outside_row s A i hi]
    rfl

def pad (T : RectState s) (i j : Fin n) : Bool :=
  if hi : i ∈ s.U then
    if hj : j ∈ s.V then T.val ⟨i,hi⟩ ⟨j,hj⟩ else false
  else false

theorem pad_cell (T : RectState s) (i : ↥s.U) (j : ↥s.V) :
    pad s T i j = T.val i j := by
  simp only [pad,dite_eq_left i.property,dite_eq_left j.property]

theorem pad_exact (T : RectState s) : Exact r c (pad s T) := by
  constructor
  · intro i
    by_cases hi : i ∈ s.U
    · have hj : i ∉ s.V := disjoint_left.mp s.disjoint hi
      simp [pad,hi,hj]
    · simp [pad,hi]
  · intro i
    by_cases hi : i ∈ s.U
    · have eq := sum_support s.V (fun j => (pad s T i j).toNat)
        (by intro j hj; simp [pad,hi,hj])
      rw [row,← eq]
      exact (sum_congr rfl fun j _ => congrArg Bool.toNat (pad_cell s T ⟨i,hi⟩ j)).trans
        (T.property.rows ⟨i,hi⟩)
    · have h : r i = 0 := by
        by_contra e
        exact hi (s.out (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [row,pad,hi,h]
  · intro j
    by_cases hj : j ∈ s.V
    · have eq := sum_support s.U (fun i => (pad s T i j).toNat)
        (by intro i hi; simp [pad,hi])
      rw [col,← eq]
      exact (sum_congr rfl fun i _ => congrArg Bool.toNat (pad_cell s T i ⟨j,hj⟩)).trans
        (T.property.cols ⟨j,hj⟩)
    · have h : c j = 0 := by
        by_contra e
        exact hj (s.inn (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [col,pad,hj,h]

def shoresEquiv : State r c ≃ RectState s where
  toFun := project s
  invFun T := ⟨pad s T,pad_exact s T⟩
  left_inv A := by
    apply Subtype.ext
    change pad s (project s A) = A.val
    funext i j
    by_cases hi : i ∈ s.U
    · by_cases hj : j ∈ s.V
      · exact pad_cell s (project s A) ⟨i,hi⟩ ⟨j,hj⟩
      · rw [outside_col s A j hj]; simp [pad,hi,hj]
    · rw [outside_row s A i hi]; simp [pad,hi]
  right_inv T := by
    apply Subtype.ext
    funext i j
    exact pad_cell s T i j

end Q8.Bip
