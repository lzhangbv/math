import DirectedKTV.FTBase

/-! A saturated cut prevents a triangle from losing its internal margins. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Cube Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {A B : State r c} {T : Triple n}

/-- Fixed margins preserve the difference of the two cut sums. -/
private def mark (s : Fin n → Prop) (x : Fin n) : ℕ := if s x then 1 else 0
private def score (s t : Fin n → Prop) (A B : Table n) (x y : Fin n) :=
  mark s x * (A x y).toNat + mark t y * (B x y).toNat

private theorem total (s t : Fin n → Prop) (A B : State r c) :
    (∑ x, ∑ y, score s t A.val B.val x y) =
    (∑ x, mark s x * r x) + (∑ y, mark t y * c y) := by
  simp only [score,sum_add_distrib]
  rw [sum_comm (f:=fun x y => mark t y * (B.val x y).toNat)]
  simp only [← mul_sum]
  change (∑ x, mark s x * row A.val x) + (∑ y, mark t y * col B.val y) = _
  simp only [A.property.rows,B.property.cols]

theorem cut_fixed (A B : State r c) (s t : Fin n → Prop) (b : Bool)
    (h : ∀ x y, x ≠ y → s x → ¬ t y → A.val x y = b)
    (g : ∀ x y, x ≠ y → ¬ s x → t y → A.val x y = !b)
    (x y) (hx : s x) (hy : ¬ t y) : A.val x y = B.val x y := by
  have eq : (∑ i, ∑ j, score s t A.val B.val i j) =
      ∑ i, ∑ j, score s t B.val A.val i j := by rw [total,total]
  have le (i j) :
      if b then score s t A.val B.val i j ≥ score s t B.val A.val i j
      else score s t A.val B.val i j ≤ score s t B.val A.val i j := by
    by_cases e : i=j
    · subst j; simp [score,A.property.diag,B.property.diag]
    by_cases hi : s i
    · by_cases hj : t j
      · simp [score,mark,hi,hj,Nat.add_comm]
      · cases b <;> cases hb : B.val i j <;> simp [score,mark,hi,hj,h i j e hi hj,hb]
    · by_cases hj : t j
      · cases b <;> cases hb : B.val i j <;> simp [score,mark,hi,hj,g i j e hi hj,hb]
      · simp [score,mark,hi,hj]
  have eq' : score s t A.val B.val x y = score s t B.val A.val x y := by
    cases b
    · simp only [Bool.false_eq_true,↓reduceIte] at le
      have hh := (sum_eq_sum_iff_of_le (s:=univ)
        (fun i _ => sum_le_sum (s:=univ) (fun j _ => le i j))).mp eq x (mem_univ x)
      exact (sum_eq_sum_iff_of_le (s:=univ) (fun j _ => le x j)).mp hh y (mem_univ y)
    · simp only [↓reduceIte,ge_iff_le] at le
      have hh := (sum_eq_sum_iff_of_le (s:=univ)
        (fun i _ => sum_le_sum (s:=univ) (fun j _ => le i j))).mp eq.symm x (mem_univ x)
      exact ((sum_eq_sum_iff_of_le (s:=univ) (fun j _ => le x j)).mp hh y (mem_univ y)).symm
  simp [score,mark,hx,hy] at eq'
  revert eq'
  cases A.val x y <;> cases B.val x y <;> decide

def ConstantRows (M : Table n) (T : Triple n) :=
  ∀ x, x ∉ verts T → ∀ a b, M x (T a) = M x (T b)
def ConstantCols (M : Table n) (T : Triple n) :=
  ∀ y, y ∉ verts T → ∀ a b, M (T a) y = M (T b) y
def Outside (M : Table n) (T : Triple n) (i j : Fin n) (b : Bool) :=
  i ∉ verts T ∧ j ∉ verts T ∧ i ≠ j ∧ M i j = b ∧
  (∀ a, M i (T a) = !b) ∧ (∀ a, M (T a) j = !b)

theorem stable_rows (A B : State r c)
    (hr : ConstantRows A.val T) (hc : ConstantCols A.val T)
    (no : ∀ i j b, ¬Outside A.val T i j b)
    (i : Fin n) (hi : i ∉ verts T) (a : Fin 3) :
    A.val i (T a) = B.val i (T a) := by
  let b := A.val i (T 0)
  let s := fun x => x ∉ verts T ∧ A.val x (T 0) = b
  let t := fun y => y ∉ verts T ∧ A.val (T 0) y = !b
  apply cut_fixed A B s t b _ _ i (T a) ⟨hi,rfl⟩ (fun h => h.1 (vertex_mem T a))
  · intro x y hxy hs ht
    by_cases hy : y ∈ verts T
    · obtain ⟨j,rfl⟩ := mem_verts.mp hy
      exact (hr x hs.1 j 0).trans hs.2
    have eq : A.val (T 0) y = b := Bool.not_eq_not.mp (fun e => ht ⟨hy,e⟩)
    by_contra he
    apply no x y (!b)
    rw [Outside,Bool.not_not]
    exact ⟨hs.1,hy,hxy,Bool.eq_not_of_ne he,
      fun j => (hr x hs.1 j 0).trans hs.2, fun j => (hc y hy j 0).trans eq⟩
  · intro x y hxy hs ht
    by_cases hx : x ∈ verts T
    · obtain ⟨j,rfl⟩ := mem_verts.mp hx
      exact (hc y ht.1 j 0).trans ht.2
    have eq : A.val x (T 0) = !b := Bool.eq_not_of_ne (fun e => hs ⟨hx,e⟩)
    by_contra he
    exact no x y b ⟨hx,ht.1,hxy,Bool.not_eq_not.mp he,
      fun j => (hr x hx j 0).trans eq,fun j => (hc y ht.1 j 0).trans ht.2⟩

theorem stable_cols (A B : State r c)
    (hr : ConstantRows A.val T) (hc : ConstantCols A.val T)
    (no : ∀ i j b, ¬Outside A.val T i j b)
    (j : Fin n) (hj : j ∉ verts T) (a : Fin 3) :
    A.val (T a) j = B.val (T a) j :=
  stable_rows (transpose A) (transpose B) (T:=T) hc hr
    (fun i j b h => no j i b ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.1,h.2.2.2.2.2,h.2.2.2.2.1⟩)
    j hj a

private theorem classify : ∀ (x y z u v w : Bool),
    x.toNat + y.toNat = 1 →
    z.toNat + u.toNat = 1 →
    v.toNat + w.toNat = 1 →
    z.toNat + v.toNat = 1 →
    x.toNat + w.toNat = 1 →
    y = (!x) ∧ z = (!x) ∧ u = x ∧ v = x ∧ w = (!x) := by decide

theorem from_degrees (B : State r c)
    (hr : ∀ i, ∑ x ∈ verts T, (B.val (T i) x).toNat = 1)
    (hc : ∀ i, ∑ x ∈ verts T, (B.val x (T i)).toNat = 1) :
    Induced B.val T := by
  have r₀ := hr 0
  have r₁ := hr 1
  have r₂ := hr 2
  have c₀ := hc 0
  have c₁ := hc 1
  simp only [verts,sum_image T.injective.injOn,Fin.sum_univ_three,B.property.diag,
    Bool.toNat_false,zero_add,add_zero] at r₀ r₁ r₂ c₀ c₁
  obtain ⟨hy,hz,hu,hv,hw⟩ := classify _ _ _ _ _ _ r₀ r₁ r₂ c₀ c₁
  refine ⟨B.val (T 0) (T 1),?_⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,B.property.diag,hy,hz,hu,hv,hw] <;> rfl

theorem isolated_forced (A : State r c) (hi : Induced A.val T)
    (hr : ConstantRows A.val T) (hc : ConstantCols A.val T)
    (no : ∀ i j b, ¬Outside A.val T i j b) : Forced r c T := by
  intro B
  apply from_degrees
  · intro i
    have eq := (B.property.rows (T i)).trans (A.property.rows (T i)).symm
    unfold row at eq
    rw [← sum_add_sum_compl (verts T),← sum_add_sum_compl (verts T)
      (fun x => (A.val (T i) x).toNat)] at eq
    have he := sum_congr (s₁:=(verts T)ᶜ) rfl (fun x hx => congrArg Bool.toNat
      (stable_cols A B hr hc no x (mem_compl.mp hx) i))
    rw [he,outdeg hi i] at eq
    exact Nat.add_right_cancel eq
  · intro i
    have eq := (B.property.cols (T i)).trans (A.property.cols (T i)).symm
    unfold col at eq
    rw [← sum_add_sum_compl (verts T),← sum_add_sum_compl (verts T)
      (fun x => (A.val x (T i)).toNat)] at eq
    have he := sum_congr (s₁:=(verts T)ᶜ) rfl (fun x hx => congrArg Bool.toNat
      (stable_rows A B hr hc no x (mem_compl.mp hx) i))
    rw [he,indeg hi i] at eq
    exact Nat.add_right_cancel eq

end Q8.Force
