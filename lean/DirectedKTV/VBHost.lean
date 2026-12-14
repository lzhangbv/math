import DirectedKTV.VBRect

/-! The bipartite host of Sections 2 and 4.1. Labels coincide across
shores exactly on the forbidden matching. Padding uses a + b labels
but each positive support has size at most max a b. -/
noncomputable section
namespace Q8
open Repair Kernel Finset
open scoped Classical

structure Matching (a b : ℕ) where
  edge : Fin a → Fin b → Prop
  rows : ∀ {i j k}, edge i j → edge i k → j = k
  cols : ∀ {i j k}, edge i k → edge j k → i = j

namespace Matching
variable {a b : ℕ}
abbrev Mat (a b : ℕ) := Fin a → Fin b → Bool

def rowLabel (b : ℕ) (i : Fin a) := Fin.castAdd b i
def colLabel (M : Matching a b) (j : Fin b) :=
  if h : ∃ i, M.edge i j then rowLabel b h.choose else Fin.natAdd a j
theorem row_inj (b : ℕ) : Function.Injective (rowLabel (a:=a) b) :=
  Fin.castAdd_injective _ _

private theorem distinct (i : Fin a) (j : Fin b) : rowLabel b i ≠ Fin.natAdd a j := by
  intro h
  have : i.val = a + j.val := congrArg Fin.val h
  omega

variable (M : Matching a b)

@[simp] theorem cross (i : Fin a) (j : Fin b) :
    rowLabel b i = M.colLabel j ↔ M.edge i j := by
  unfold colLabel
  split
  · rename_i h
    exact ⟨fun e => (row_inj b e).symm ▸ h.choose_spec,
      fun he => congrArg _ (M.cols he h.choose_spec)⟩
  rename_i h
  exact iff_of_false (distinct i j) (fun e => h ⟨i,e⟩)

theorem col_inj : Function.Injective M.colLabel := by
  intro j k e
  by_cases h : ∃ i, M.edge i j
  · obtain ⟨i,hi⟩ := h
    exact M.rows hi ((M.cross i k).mp (((M.cross i j).mpr hi).trans e))
  by_cases g : ∃ i, M.edge i k
  · obtain ⟨i,hi⟩ := g
    exact (h ⟨i,(M.cross i j).mp (((M.cross i k).mpr hi).trans e.symm)⟩).elim
  simp [colLabel,h,g] at e
  exact e

section Padding
variable {m k : ℕ} (e : Fin k → Fin m) (r : Margin k)

def pad (u : Fin m) : ℕ := if h : ∃ i, e i = u then r h.choose else 0
theorem pad_on (he : Function.Injective e) (i : Fin k) : pad e r (e i) = r i := by
  unfold pad
  split
  · rename_i h
    exact congrArg _ (he h.choose_spec)
  rename_i h
  exact (h ⟨i,rfl⟩).elim

theorem active_preimage {u : Fin m} (h : u ∈ Reduced.active (pad e r)) : ∃ i, e i = u := by
  by_contra h'
  exact (mem_filter.mp h).2 (by rw [pad,dite_eq_right h'])

theorem active_le : (Reduced.active (pad e r)).card ≤ k := by
  have hs : Reduced.active (pad e r) ⊆ univ.image e := by
    intro u h
    obtain ⟨i,rfl⟩ := active_preimage e r h
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

private theorem supported (he : Function.Injective e) (f : Fin m → ℕ)
    (hf : ∀ u, ¬(∃ i, e i = u) → f u = 0) :
    ∑ i, f (e i) = ∑ u, f u := by
  rw [←sum_image he.injOn]
  apply sum_subset (subset_univ _)
  intro u _ h
  exact hf u (fun ⟨i,hi⟩ => h (mem_image.mpr ⟨i,mem_univ _,hi⟩))
end Padding

variable (r : Margin a) (c : Margin b)
def Fits (T : Mat a b) : Prop :=
  (∀ i j, M.edge i j → T i j = false) ∧
  (∀ i, (∑ j, (T i j).toNat) = r i) ∧ (∀ j, (∑ i, (T i j).toNat) = c j)
abbrev Fiber := {T : Mat a b // M.Fits r c T}
abbrev Padded := State (pad (rowLabel b) r) (pad M.colLabel c)
theorem row_le : (Reduced.active (pad (rowLabel b) r)).card ≤ max a b :=
  (active_le _ _).trans (le_max_left _ _)
theorem col_le : (Reduced.active (pad M.colLabel c)).card ≤ max a b :=
  (active_le _ _).trans (le_max_right _ _)

variable {M r c}
theorem in_support {X : M.Padded r c} {u v : Fin (a+b)} (h : X.val u v = true) :
    (∃ i, rowLabel b i = u) ∧ (∃ j, M.colLabel j = v) :=
  ⟨active_preimage _ _ (Reduced.occupied_active (A:=X) h).1,
   active_preimage _ _ (Reduced.occupied_active (A:=X) h).2⟩

theorem off_row (X : M.Padded r c) (u : Fin (a+b)) (h : ¬ ∃ i, rowLabel b i = u)
    (v : Fin (a+b)) : X.val u v = false :=
  Bool.eq_false_iff.mpr fun e => h (in_support (X:=X) e).1
theorem off_col (X : M.Padded r c) (v : Fin (a+b)) (h : ¬ ∃ j, M.colLabel j = v)
    (u : Fin (a+b)) : X.val u v = false :=
  Bool.eq_false_iff.mpr fun e => h (in_support (X:=X) e).2

def project (X : M.Padded r c) : M.Fiber r c := by
  refine ⟨fun i j => X.val (rowLabel b i) (M.colLabel j),?_,?_,?_⟩
  · intro i j h
    simp only [←(M.cross i j).mpr h]
    exact X.property.diag _
  · intro i
    refine (supported _ M.col_inj (fun y => (X.val (rowLabel b i) y).toNat) ?_).trans
      ((X.property.rows _).trans (pad_on _ _ (row_inj b) i))
    intro u h
    rw [off_col X u h]; rfl
  intro j
  refine (supported _ (row_inj b) (fun x => (X.val x (M.colLabel j)).toNat) ?_).trans
    ((X.property.cols _).trans (pad_on _ _ M.col_inj j))
  intro u h
  rw [off_row X u h]; rfl

def extend (T : M.Fiber r c) (u v : Fin (a+b)) :=
  if hi : ∃ i, rowLabel b i = u then
    if hj : ∃ j, M.colLabel j = v then T.val hi.choose hj.choose else false
  else false

theorem extend_cell (T : M.Fiber r c) (i : Fin a) (j : Fin b) :
    extend T (rowLabel b i) (M.colLabel j) = T.val i j := by
  have hi : ∃ k, rowLabel b k = rowLabel b i := ⟨i,rfl⟩
  have hj : ∃ k, M.colLabel k = M.colLabel j := ⟨j,rfl⟩
  rw [extend,dite_eq_left hi,dite_eq_left hj,row_inj b hi.choose_spec,M.col_inj hj.choose_spec]

def lift (T : M.Fiber r c) : M.Padded r c := by
  refine ⟨extend T,?_,?_,?_⟩
  · intro u
    unfold extend
    split
    · rename_i hi
      split
      · rename_i hj
        exact T.property.1 _ _ ((M.cross _ _).mp (hi.choose_spec.trans hj.choose_spec.symm))
      rfl
    rfl
  · intro u
    by_cases h : ∃ i, rowLabel b i = u
    · obtain ⟨i,rfl⟩ := h
      have e := supported _ M.col_inj (fun v => (extend T (rowLabel b i) v).toNat)
        (fun v hv => by simp [extend,hv])
      rw [row,←e,pad_on _ _ (row_inj b)]
      simp only [extend_cell]; exact T.property.2.1 i
    simp [row,extend,pad,h]
  intro v
  by_cases h : ∃ j, M.colLabel j = v
  · obtain ⟨j,rfl⟩ := h
    have e := supported _ (row_inj b) (fun u => (extend T u (M.colLabel j)).toNat)
      (fun u hu => by simp [extend,hu])
    rw [col,←e,pad_on _ _ M.col_inj]
    simp only [extend_cell]; exact T.property.2.2 j
  simp [col,extend,pad,h]

def equiv (M : Matching a b) (r : Margin a) (c : Margin b) : M.Padded r c ≃ M.Fiber r c where
  toFun := project
  invFun := lift
  left_inv X := by
    apply Subtype.ext
    funext u v
    change extend (project X) u v = _
    by_cases hi : ∃ i, rowLabel b i = u
    · obtain ⟨i,rfl⟩ := hi
      by_cases hj : ∃ j, M.colLabel j = v
      · obtain ⟨j,rfl⟩ := hj
        exact extend_cell (project X) i j
      rw [off_col X v hj]; simp [extend,hj]
    rw [off_row X u hi]; simp [extend,hi]
  right_inv T := by
    apply Subtype.ext
    exact funext fun i => funext fun j => extend_cell T i j

end Matching
end Q8
