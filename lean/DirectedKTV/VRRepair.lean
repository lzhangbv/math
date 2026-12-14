import DirectedKTV.Near

/-! Lemma 3.1. The first unmatched opening parenthesis is the step
following the last minimum of the prefix walk. In the image, the first
minimum is exactly one place later. Zero letters keep their row labels. -/
namespace Q8.Rev
open Repair Sharp Finset
variable {m : ℕ} {r c : Margin m} {A : Table m} {x y : Fin m}

def letter (A : Table m) (x y i : Fin m) : ℤ :=
  if i = x ∨ i = y then 0 else (A i x).toNat - ((A i y).toNat:ℤ)
def walk (A : Table m) (x y : Fin m) (k : ℕ) : ℤ :=
  ∑ i ∈ range k, if h : i < m then letter A x y ⟨i,h⟩ else 0

theorem positive (h : Raw r c A x y) (ho : c y ≤ c x) (ne : x ≠ y) :
    0 < walk A x y m := by
  have h1 := rawDiff h ne ho
  have e (i : Fin m) :
      ((A i x).toNat:ℤ) ≤ letter A x y i + (A i y).toNat + (if i=y then (1:ℤ) else 0) := by
    unfold letter
    by_cases ix : i=x
    · subst i; simp [h.diag,ne]
    by_cases iy : i=y
    · subst i; cases A y x <;> simp [h.diag]
    simp [ix,iy]
  have b := sum_le_sum (s:=univ) fun i _ => e i
  unfold walk
  rw [← sum_fin_eq_sum_range]
  simp only [sum_add_distrib,← Nat.cast_sum, sum_ite_eq',mem_univ,ite_true] at b
  unfold col at h1
  omega

def Low (f : ℕ → ℤ) (m k : ℕ) := k ≤ m ∧ ∀ i, i ≤ m → f k ≤ f i

theorem last_low (f : ℕ → ℤ) (m : ℕ) : ∃ k, Low f m k ∧ ∀ j, k < j → j ≤ m → f k < f j := by
  obtain ⟨a,ha,hm⟩ := exists_min_image (range (m+1)) f ⟨0,by simp⟩
  obtain ⟨k,hk,hg⟩ := exists_max_image ((range (m+1)).filter fun i => f i = f a) id
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨mem,e⟩ := mem_filter.mp hk
  refine ⟨k,⟨by simpa using mem,fun i hi => e.le.trans (hm i (by simpa))⟩,?_⟩
  intro j hj hm'
  refine lt_of_le_of_ne (e.le.trans (hm j (by simpa))) ?_
  intro eq
  exact hj.not_ge (hg j (mem_filter.mpr ⟨by simpa,eq.symm.trans e⟩))

theorem first_low (f : ℕ → ℤ) (m : ℕ) : ∃ k, Low f m k ∧ ∀ j, j < k → f k < f j := by
  obtain ⟨a,ha,hm⟩ := exists_min_image (range (m+1)) f ⟨0,by simp⟩
  obtain ⟨k,hk,hg⟩ := exists_min_image ((range (m+1)).filter fun i => f i = f a) id
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨mem,e⟩ := mem_filter.mp hk
  refine ⟨k,⟨by simpa using mem,fun i hi => e.le.trans (hm i (by simpa))⟩,?_⟩
  intro j hj
  have hj' : j ∈ range (m+1) := mem_range.mpr (hj.trans (mem_range.mp mem))
  refine lt_of_le_of_ne (e.le.trans (hm j hj')) ?_
  intro eq
  exact hj.not_ge (hg j (mem_filter.mpr ⟨hj',eq.symm.trans e⟩))

noncomputable def fixAt (A : Table m) (x y : Fin m) :=
  let k := (last_low (walk A x y) m).choose
  if x=y then A else if e : k<m then move A ⟨k,e⟩ x y else A
noncomputable def undo (B : Table m) (x y : Fin m) :=
  let j := (first_low (walk B x y) m).choose
  if x=y then B else if e : j-1<m then move B ⟨j-1,e⟩ y x else B

theorem shifted_walk {i : Fin m} (ne : x ≠ y) (e : letter A x y i = 1) (k : ℕ) :
    walk (move A i x y) x y k = walk A x y k - (if i.val < k then 2 else 0) := by
  have a : i ≠ x ∧ i ≠ y := by unfold letter at e; split at e <;> grind
  unfold walk
  have eq (j : ℕ) :
      (if h : j < m then letter (move A i x y) x y ⟨j,h⟩ else 0) =
      (if h : j < m then letter A x y ⟨j,h⟩ else 0) - (if j=i.val then 2 else 0) := by
    by_cases h : j=i.val
    · subst j
      simp only [i.isLt,↓reduceDIte,Fin.eta,e,ite_true]
      simp [letter,move,a.1,a.2,ne.symm]
    by_cases z : j<m
    · have diff : (⟨j,z⟩ : Fin m) ≠ i := fun he => h (congrArg Fin.val he)
      simp [letter,z,h,move,diff]
    simp [h,z]
  simp_rw [eq]
  simp only [sum_sub_distrib,sum_ite_eq',mem_range]

theorem fixed (h : Raw r c A x y) (ho : c y ≤ c x) :
    Exact r c (fixAt A x y) ∧ undo (fixAt A x y) x y = A ∧
    (x=y → fixAt A x y = A) ∧
    ∃ i, (x=y ∨ (GoodRow A x y i ∧ fixAt A x y = move A i x y)) ∧
      ∀ s t, A s t ≠ fixAt A x y s t → s=i ∧ (t=x ∨ t=y) := by
  by_cases ne : x=y
  · subst y
    have ha : Exact r c A := ⟨h.diag,h.rows,fun j => Nat.add_right_cancel (h.cols j)⟩
    simp [fixAt,undo,ha]
    exact ⟨x⟩
  let f := walk A x y
  let k := (last_low f m).choose
  obtain ⟨⟨hk,hm⟩,lt⟩ := (last_low f m).choose_spec
  change k ≤ m at hk
  have hk' : k < m := by
    have b : f k ≤ 0 := (hm 0 (by omega)).trans (by simp [f,walk])
    exact lt_of_le_of_ne hk (by intro e; rw [e] at b; exact (positive h ho ne).not_ge b)
  let i : Fin m := ⟨k,hk'⟩
  have rise : f (k+1) = f k + letter A x y i := by
    simp [f,walk,sum_range_succ,hk',i]
  have l : letter A x y i = 1 := by
    have g : f k < f (k+1) := lt _ (Nat.lt_succ_self k) hk'
    have a : 0 < letter A x y i := by omega
    unfold letter at a ⊢
    split at a
    · omega
    · rename_i hn
      rw [ite_eq_right hn]
      cases e : A i x <;> cases q : A i y <;> simp [e,q] at a ⊢
  have row : GoodRow A x y i := by
    unfold GoodRow; unfold letter at l
    split at l
    · omega
    · rename_i hn
      refine ⟨fun q => hn (.inr q),?_⟩
      cases e : A i x <;> cases q : A i y <;> simp [e,q] at l ⊢
  let B := move A i x y
  have fix : fixAt A x y = B := by
    simp only [fixAt,ite_eq_right ne]
    exact dite_eq_left hk'
  rw [fix]
  refine ⟨(moves h ne row).1,?_,fun e => (ne e).elim,i,.inr ⟨row,rfl⟩,?_⟩
  · let g := walk B x y
    let j := (first_low g m).choose
    obtain ⟨⟨hj,mi⟩,ear⟩ := (first_low g m).choose_spec
    have form (u : ℕ) : g u = f u - (if k < u then 2 else 0) := shifted_walk ne l u
    have mi' : g j ≤ g (k+1) := mi _ hk'
    have after : g (k+1) = f k - 1 := by rw [form,ite_eq_left (Nat.lt_succ_self _),rise,l]; omega
    have ke : j = k+1 := by
      rcases lt_trichotomy j (k+1) with u|u|u
      · have b : f k ≤ f j := hm _ hj
        rw [form,ite_eq_right (by omega : ¬k<j),after] at mi'
        omega
      · exact u
      have b : f k < f j := lt j (by omega) hj
      have a : g j < g (k+1) := ear _ u
      rw [form,ite_eq_left (by omega : k<j),after] at a
      omega
    have eq : j-1=k := by omega
    have inv : undo B x y = move B i y x := by
      change (if x=y then B else if e : j-1<m then move B ⟨j-1,e⟩ y x else B) = _
      simp [ne,eq,hk',i]
    exact inv.trans (back ne row (h.diag i)).2
  intro s t he
  unfold B move at he
  split_ifs at he <;> grind

theorem injective_repair (r c : Margin m) (ho : c y ≤ c x) :
    Set.InjOn (fun A => fixAt A x y) {A | Raw r c A x y} := by
  intro A ha B hb e
  exact (fixed ha ho).2.1.symm.trans ((congrArg (fun Z => undo Z x y) e).trans (fixed hb ho).2.1)
end Q8.Rev
