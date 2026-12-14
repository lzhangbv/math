import DirectedKTV.FTBase

/-! An explicit opposite-row switch, also used for six-cycle simulations. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Cube Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}
variable {A : State r c} {i j a b : Fin n}

def rect (A : Table n) (i j a b : Fin n) : Table n :=
  fun x y => if (x = i ∨ x = j) ∧ (y = a ∨ y = b) then !(A x y) else A x y

@[simp] theorem rect_rect (A : Table n) (i j a b : Fin n) :
    rect (rect A i j a b) i j a b = A := by
  funext x y
  unfold rect
  split <;> simp

structure Pattern (A : Table n) (i j a b : Fin n) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  ja : j ≠ a
  jb : j ≠ b
  old : A i a = true
  vacant : A i b = false
  other : A j b = true
  empty : A j a = false

variable {M : Table n}

theorem Pattern.distinct (h : Pattern M i j a b) : i ≠ j ∧ a ≠ b :=
  ⟨by rintro rfl; have := h.old; simp [h.empty] at this,
   by rintro rfl; have := h.old; simp [h.vacant] at this⟩

theorem Pattern.switch (h : Pattern M i j a b) : Switch M (rect M i j a b) := by
  refine ⟨i,j,a,b,h.old,h.vacant,h.other,h.empty,?_,?_,?_,?_,?_⟩
  · simp [rect,h.old]
  · simp [rect,h.vacant]
  · simp [rect,h.other]
  · simp [rect,h.empty]
  · intro x y hn
    simp only [rect,ite_eq_right hn]

theorem Pattern.exact (h : Pattern A.val i j a b) : Exact r c (rect A.val i j a b) := by
  obtain ⟨ij,ab⟩ := h.distinct
  refine ⟨?_,?_,?_⟩
  · intro x
    have neg : ¬((x = i ∨ x = j) ∧ (x = a ∨ x = b)) := by
      rintro ⟨rfl|rfl,hd|hd⟩
      · exact h.ia hd
      · exact h.ib hd
      · exact h.ja hd
      · exact h.jb hd
    simp only [rect,ite_eq_right neg,A.property.diag]
  · intro x
    rw [← A.property.rows x]
    by_cases hx : x = i ∨ x = j
    · unfold row
      apply from_piece (s:={a,b})
      · rcases hx with rfl|rfl <;>
          simp [rect,ab,h.old,h.vacant,h.other,h.empty]
      · intro y hy
        simp only [mem_insert,mem_singleton] at hy
        simp [rect,hy]
    · simp only [row,rect,hx,false_and,↓reduceIte]
  · intro y
    rw [← A.property.cols y]
    by_cases hy : y = a ∨ y = b
    · unfold col
      apply from_piece (s:={i,j})
      · rcases hy with rfl|rfl <;>
          simp [rect,ij,h.old,h.vacant,h.other,h.empty]
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        simp [rect,hx]
    · simp only [col,rect,hy,and_false,↓reduceIte]

def stepBox (A : State r c) (i j a b) (h : Pattern A.val i j a b) : State r c :=
  ⟨rect A.val i j a b,h.exact⟩

private theorem pin_cases :
    ∀ (d u v w : Bool), ¬(u=v ∧ v=w) →
      ∃ p q s : Fin 3, p ≠ q ∧ p ≠ s ∧ tri d p q = true ∧ tri d p s = false ∧
        ![u,v,w] q = false ∧ ![u,v,w] s = true := by decide +kernel

theorem witness_row {T : Triple n} (h : Induced M T) (hi : i ∉ verts T)
    (hn : ¬∀ u v : Fin 3, M i (T u) = M i (T v)) :
    ∃ p q s, Pattern M (T p) i (T q) (T s) := by
  let g := ![M i (T 0), M i (T 1), M i (T 2)]
  have eq (u : Fin 3) : g u = M i (T u) := by fin_cases u <;> rfl
  have bad : ¬ (M i (T 0) = M i (T 1) ∧ M i (T 1) = M i (T 2)) := by
    rintro ⟨h0,h1⟩
    apply hn
    intro u v
    fin_cases u <;> fin_cases v <;> simp [h0,h1]
  obtain ⟨d,hd⟩ := h
  obtain ⟨p,q,s,pq,ps,hq,hs,eq1,eq2⟩ := pin_cases d _ _ _ bad
  exact ⟨p,q,s,T.injective.ne pq,T.injective.ne ps,
    fun e => hi (e.symm ▸ vertex_mem T q),fun e => hi (e.symm ▸ vertex_mem T s),
    (hd _ _).trans hq, (hd _ _).trans hs,(eq s).symm.trans eq2,(eq q).symm.trans eq1⟩

theorem Forced.outside_row {T : Triple n} (h : Forced r c T)
    (A : State r c) (i : Fin n) (hi : i ∉ verts T) :
    ∀ u v : Fin 3, A.val i (T u) = A.val i (T v) := by
  by_contra bad
  obtain ⟨p,q,s,pat⟩ := witness_row (h A) hi bad
  let B := stepBox A _ _ _ _ pat
  obtain ⟨d,hd⟩ := h A
  obtain ⟨f,hf⟩ := h B
  have keep (u v : Fin 3) (hu : u ≠ p) :
      B.val (T u) (T v) = A.val (T u) (T v) := by
    have ne : T u ≠ i := fun e => hi (e ▸ vertex_mem T u)
    simp [B,stepBox,rect,T.injective.ne hu,ne]
  have hh : f = d := by
    have hh := (hf q s).symm.trans ((keep q s (fun he => pat.ia (congrArg T he.symm))).trans (hd q s))
    have ne : q ≠ s := fun e => pat.distinct.2 (congrArg T e)
    have uniq : ∀ (q s : Fin 3) (d f : Bool), q ≠ s → tri f q s = tri d q s → f = d := by decide
    exact uniq q s d f ne hh
  have hg := hf p q
  rw [hh,← hd p q] at hg
  simp [B,stepBox,rect] at hg

theorem Forced.outside_col {T : Triple n} (h : Forced r c T)
    (A : State r c) (i : Fin n) (hi : i ∉ verts T) :
    ∀ u v : Fin 3, A.val (T u) i = A.val (T v) i :=
  h.transpose.outside_row (Force.transpose A) i hi

end Q8.Force
