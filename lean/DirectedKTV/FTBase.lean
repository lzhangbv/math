import DirectedKTV.CubeMoves
import DirectedKTV.Walk

/-! Forced triples are defined by the full fibre, without fixing orientations. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Cube Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}
abbrev Triple (n : ℕ) := Fin 3 ↪ Fin n

def verts (T : Triple n) := univ.image T
theorem mem_verts {T : Triple n} {x : Fin n} : x ∈ verts T ↔ ∃ i, T i = x := by
  simp [verts]
@[simp] theorem vertex_mem (T : Triple n) (i : Fin 3) : T i ∈ verts T :=
  mem_verts.mpr ⟨_,rfl⟩
@[simp] theorem size (T : Triple n) : (verts T).card = 3 := by
  rw [verts,card_image_of_injective _ T.injective]
  simp

def Induced (A : Table n) (T : Triple n) :=
  ∃ b, ∀ i j : Fin 3, A (T i) (T j) = tri b i j
def Forced (r c : Margin n) (T : Triple n) := ∀ A : State r c, Induced A.val T

def transpose (A : State r c) : State c r :=
  ⟨fun x y => A.val y x, A.property.diag, A.property.cols, A.property.rows⟩

theorem Forced.transpose {T : Triple n} (h : Forced r c T) : Forced c r T := by
  intro A
  obtain ⟨b,hb⟩ := h (Force.transpose A)
  have eq : ∀ b i j, tri b j i = tri (!b) i j := by decide
  exact ⟨!b,fun i j => (hb j i).trans (eq b i j)⟩

theorem induced_val {A : Table n} {T : Triple n} (h : Induced A T) (i j : Fin 3) :
    A (T i) (T j) = tri (A (T 0) (T 1)) i j := by
  obtain ⟨b,hb⟩ := h
  rw [hb,hb]
  rfl

theorem indeg {A : Table n} {T : Triple n} (h : Induced A T) (i : Fin 3) :
    ∑ x ∈ verts T, (A x (T i)).toNat = 1 := by
  obtain ⟨b,hb⟩ := h
  rw [verts,sum_image T.injective.injOn,Fin.sum_univ_three]
  simp only [hb,tri_col]
theorem outdeg {A : Table n} {T : Triple n} (h : Induced A T) (i : Fin 3) :
    ∑ x ∈ verts T, (A (T i) x).toNat = 1 := by
  obtain ⟨b,hb⟩ := h
  rw [verts,sum_image T.injective.injOn,Fin.sum_univ_three]
  simp only [hb,tri_row]

theorem from_piece {s : Finset (Fin n)} {f g : Fin n → Bool}
    (hi : ∑ i ∈ s, (f i).toNat = ∑ i ∈ s, (g i).toNat)
    (ho : ∀ i, i ∉ s → f i = g i) :
    ∑ i, (f i).toNat = ∑ i, (g i).toNat := by
  rw [← sum_add_sum_compl s,← sum_add_sum_compl s (fun i => (g i).toNat),hi]
  exact congrArg (_ + ·) (sum_congr rfl fun i h => congrArg Bool.toNat (ho i (mem_compl.mp h)))

theorem flip_induced {A : Table n} {T : Triple n} (h : Induced A T) :
    Induced (triFlip A (verts T)) T := by
  obtain ⟨b,hb⟩ := h
  have eq : ∀ b i j, (if i ≠ j then !(tri b i j) else tri b i j) = tri (!b) i j := by decide
  refine ⟨!b, fun i j => ?_⟩
  simp only [triFlip,vertex_mem,true_and,ne_eq,T.injective.eq_iff,hb]
  exact eq b i j

theorem flip_exact {A : State r c} {T : Triple n} (h : Induced A.val T) :
    Exact r c (triFlip A.val (verts T)) := by
  refine ⟨fun i => by simp [triFlip,A.property.diag],?_,?_⟩
  · intro i
    rw [← A.property.rows i]
    by_cases hm : i ∈ verts T
    · obtain ⟨j,rfl⟩ := mem_verts.mp hm
      exact from_piece ((outdeg (flip_induced h) j).trans (outdeg h j).symm)
        (fun x hx => by simp [triFlip,hx])
    · simp [row,triFlip,hm]
  · intro j
    rw [← A.property.cols j]
    by_cases hm : j ∈ verts T
    · obtain ⟨i,rfl⟩ := mem_verts.mp hm
      exact from_piece (f:=fun x => triFlip A.val (verts T) x (T i))
        (g:=fun x => A.val x (T i))
        ((indeg (flip_induced h) i).trans (indeg h i).symm)
        (fun x hx => by simp [triFlip,hx])
    · simp [col,triFlip,hm]

def flip (A : State r c) (T : Triple n) (h : Induced A.val T) : State r c :=
  ⟨triFlip A.val (verts T),flip_exact h⟩

theorem verts_cases {T : Triple n} {i : Fin n} (h : i ∈ verts T) :
    i = T 0 ∨ i = T 1 ∨ i = T 2 := by
  obtain ⟨j,rfl⟩ := mem_verts.mp h
  fin_cases j <;> simp

theorem flip_triangle {A : State r c} {T : Triple n} (h : Induced A.val T) :
    Triangle A.val (flip A T h).val := by
  have eq (i j : Fin 3) (hne : i ≠ j) :
      (flip A T h).val (T i) (T j) = !(A.val (T i) (T j)) := by
    simp [flip,triFlip,T.injective.ne hne]
  have out (x y) (ho : ¬(x ∈ verts T ∧ y ∈ verts T ∧ x ≠ y)) :
      A.val x y = (flip A T h).val x y := by simp only [flip,triFlip,ite_eq_right ho]
  obtain ⟨b,hb⟩ := h
  cases b
  · refine ⟨T 0,T 2,T 1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try (rw [eq _ _ (by decide),hb];rfl)
    all_goals try (rw [hb];rfl)
    intro x y hn
    apply out
    rintro ⟨hx,hy,hxy⟩
    exact hn ⟨(verts_cases hx).imp_right Or.symm,(verts_cases hy).imp_right Or.symm,hxy⟩
  · refine ⟨T 0,T 1,T 2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try (rw [eq _ _ (by decide),hb];rfl)
    all_goals try (rw [hb];rfl)
    intro x y hn
    apply out
    rintro ⟨hx,hy,hxy⟩
    exact hn ⟨verts_cases hx,verts_cases hy,hxy⟩

end Q8.Force
