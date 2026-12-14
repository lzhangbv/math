import DirectedKTV.Kernel

/-!
# Sampling interpretation of the directed switch kernel

The stochastic experiment first chooses to hold, sample an ordered
quadruple, or sample an unordered triple. Each failed proposal holds,
as does a branch whose proposal set is empty. We compute the exact
multiplicity of each successful transition and recover the kernel.
-/

noncomputable section
namespace Q8.Proposal
open Repair Moves Kernel Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {A B : State r c}

/-- Orientation matters. The old ones are exactly (0,2) and (1,3). -/
def readyQ (X : Table n) (q : Quad n) :=
  X (q 0) (q 2) = true ∧ X (q 0) (q 3) = false ∧
  X (q 1) (q 3) = true ∧ X (q 1) (q 2) = false

/-- Either orientation of an induced directed triangle is accepted. -/
def readyT (X : Table n) (s : Finset (Fin n)) :=
  ∃ i j k, s = {i,j,k} ∧ X i j = true ∧ X j k = true ∧ X k i = true ∧
    X i k = false ∧ X k j = false ∧ X j i = false

private theorem two_bits {f g : Fin n → Bool} {a b : Fin n}
    (hd : f a ≠ f b) (hg : ∀ i, g i = if i = a ∨ i = b then !(f i) else f i) :
    (∑ i, (g i).toNat) = ∑ i, (f i).toNat := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap a b) (fun i => (f i).toNat))
  apply Finset.sum_congr rfl
  intro i _
  rw [hg]
  by_cases ha : i = a
  · subst i
    rw [Equiv.swap_apply_left,ite_eq_left (.inl rfl)]
    revert hd
    cases f a <;> cases f b <;> decide
  by_cases hb : i = b
  · subst i
    rw [Equiv.swap_apply_right,ite_eq_left (.inr rfl)]
    revert hd
    cases f a <;> cases f b <;> decide
  simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem rect_exact {q : Quad n} (h : readyQ A.val q) : Exact r c (rectFlip A.val q) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  constructor
  · intro i
    have hn : ¬((i = q 0 ∨ i = q 1) ∧ (i = q 2 ∨ i = q 3)) := by
      rintro ⟨h1|h1,h2|h2⟩ <;> have := q.injective (h1.symm.trans h2) <;> contradiction
    simp [rectFlip,hn,A.property.diag]
  · intro i
    refine Eq.trans ?_ (A.property.rows i)
    by_cases hi : i = q 0 ∨ i = q 1
    · apply two_bits (a := q 2) (b := q 3)
      · rcases hi with rfl|rfl <;> simp [ha,hb,hc,hd]
      · intro x; simp [rectFlip,hi]
    · simp [row,rectFlip,hi]
  · intro j
    refine Eq.trans ?_ (A.property.cols j)
    by_cases hj : j = q 2 ∨ j = q 3
    · apply two_bits (a := q 0) (b := q 1)
      · rcases hj with rfl|rfl <;> simp [ha,hb,hc,hd]
      · intro x; simp [rectFlip,hj]
    · simp [col,rectFlip,hj]

theorem tri_exact {s : Finset (Fin n)} (h : readyT A.val s) : Exact r c (triFlip A.val s) := by
  obtain ⟨i,j,k,rfl,hij,hjk,hki,hik,hkj,hji⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at hij
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at hjk
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at hki
  constructor
  · intro x
    simp [triFlip,A.property.diag]
  · intro x
    refine Eq.trans ?_ (A.property.rows x)
    by_cases hx : x ∈ ({i,j,k} : Finset (Fin n))
    · simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · apply two_bits (a:=j) (b:=k) (by simp [hij,hik])
        intro y; simp only [triFlip,mem_insert,mem_singleton]; grind
      · apply two_bits (a:=i) (b:=k) (by simp [hji,hjk])
        intro y; simp only [triFlip,mem_insert,mem_singleton]; grind
      · apply two_bits (a:=i) (b:=j) (by simp [hki,hkj])
        intro y; simp only [triFlip,mem_insert,mem_singleton]; grind
    · unfold row triFlip
      simp only [hx,false_and,ite_false]
  · intro y
    refine Eq.trans ?_ (A.property.cols y)
    by_cases hy : y ∈ ({i,j,k} : Finset (Fin n))
    · simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl|rfl
      · apply two_bits (a:=j) (b:=k) (by simp [hji,hki])
        intro x; simp only [triFlip,mem_insert,mem_singleton]; grind
      · apply two_bits (a:=i) (b:=k) (by simp [hij,hkj])
        intro x; simp only [triFlip,mem_insert,mem_singleton]; grind
      · apply two_bits (a:=i) (b:=j) (by simp [hik,hjk])
        intro x; simp only [triFlip,mem_insert,mem_singleton]; grind
    · unfold col triFlip
      simp only [hy,false_and,and_false,ite_false]

def fromQuad (A : State r c) (q : Quad n) : State r c :=
  if h : readyQ A.val q then ⟨rectFlip A.val q,rect_exact h⟩ else A

def fromTriple (A : State r c) (s : Finset (Fin n)) : State r c :=
  if h : readyT A.val s then ⟨triFlip A.val s,tri_exact h⟩ else A

variable {q : Quad n} {s : Finset (Fin n)}

private theorem quad_spec (hne : A ≠ B) :
    fromQuad A q = B ↔ readyQ A.val q ∧ rectFlip A.val q = B.val := by
  unfold fromQuad
  split
  · rename_i h
    exact ⟨fun he => ⟨h,congrArg Subtype.val he⟩,fun h' => Subtype.ext h'.2⟩
  · rename_i h
    simp [h,hne]

private theorem tri_spec (hne : A ≠ B) :
    fromTriple A s = B ↔ readyT A.val s ∧ triFlip A.val s = B.val := by
  unfold fromTriple
  split
  · rename_i h
    exact ⟨fun he => ⟨h,congrArg Subtype.val he⟩,fun h' => Subtype.ext h'.2⟩
  · rename_i h
    simp [h,hne]

private theorem from_quad_switch (hne : A ≠ B) (hit : fromQuad A q = B) :
    Switch A.val B.val := by
  obtain ⟨⟨ha,hb,hc,hd⟩,hf⟩ := (quad_spec hne).mp hit
  rw [← hf]
  refine ⟨q 0,q 1,q 2,q 3,ha,hb,hc,hd,?_,?_,?_,?_,?_⟩
  · simp [rectFlip,ha]
  · simp [rectFlip,hb]
  · simp [rectFlip,hc]
  · simp [rectFlip,hd]
  · intro x y hh; simp [rectFlip,hh]

private theorem from_triple_triangle (hne : A ≠ B) (hit : fromTriple A s = B) :
    Triangle A.val B.val := by
  obtain ⟨⟨i,j,k,rfl,hij,hjk,hki,hik,hkj,hji⟩,hf⟩ := (tri_spec hne).mp hit
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at hij
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at hjk
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at hki
  rw [← hf]
  refine ⟨i,j,k,hij,hjk,hki,hik,hkj,hji,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [triFlip,hij,ij]
  · simp [triFlip,hjk,jk]
  · simp [triFlip,hki,ki]
  · simp [triFlip,hik,ki.symm]
  · simp [triFlip,hkj,jk.symm]
  · simp [triFlip,hji,ij.symm]
  · intro x y hh
    simp only [triFlip,mem_insert,mem_singleton,ite_eq_right hh]

private theorem old_location (hne : A ≠ B) (hit : fromQuad A q = B)
    {i j : Fin n} (ha : A.val i j = true) (hb : B.val i j = false) :
    (i = q 0 ∧ j = q 2) ∨ (i = q 1 ∧ j = q 3) := by
  obtain ⟨⟨_,hx,_,hy⟩,hf⟩ := (quad_spec hne).mp hit
  rw [← hf] at hb
  unfold rectFlip at hb
  split at hb
  · rename_i hh
    rcases hh with ⟨rfl|rfl,rfl|rfl⟩
    · exact .inl ⟨rfl,rfl⟩
    · simp [hx] at ha
    · simp [hy] at ha
    · exact .inr ⟨rfl,rfl⟩
  · simp [ha] at hb

/-- The only successful orderings exchange the two old arcs. -/
theorem ordered_count (hne : A ≠ B) :
    ((quads n).filter (fun q => fromQuad A q = B)).card = switchCount A B := by
  unfold switchCount
  split
  next hs =>
    obtain ⟨i,j,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,he⟩ := hs
    have ij : i ≠ j := by rintro rfl; simp [h₁] at h₄
    have ia : i ≠ a := by rintro rfl; simp [A.property.diag] at h₁
    have ib : i ≠ b := by rintro rfl; simp [B.property.diag] at h₆
    have ja : j ≠ a := by rintro rfl; simp [B.property.diag] at h₈
    have jb : j ≠ b := by rintro rfl; simp [A.property.diag] at h₃
    have ab : a ≠ b := by rintro rfl; simp [h₁] at h₂
    let p := quad i j a b ij ia ib ja jb ab
    let u := quad j i b a ij.symm jb ja ib ia ab.symm
    have diff : p ≠ u := fun hh => ij (congrArg (fun q : Quad n => q 0) hh)
    have rect : rectFlip A.val p = B.val := by
      funext x y
      change (if (x=i ∨ x=j) ∧ (y=a ∨ y=b) then !(A.val x y) else A.val x y) = _
      split
      · rename_i hxy
        rcases hxy with ⟨rfl|rfl,rfl|rfl⟩ <;> simp_all
      · exact he x y ‹_›
    have rev : rectFlip A.val u = B.val := by
      rw [← rect]; funext x y
      change (if (x=j ∨ x=i) ∧ (y=b ∨ y=a) then !(A.val x y) else A.val x y) =
        (if (x=i ∨ x=j) ∧ (y=a ∨ y=b) then !(A.val x y) else A.val x y)
      simp only [or_comm]
    have hp : fromQuad A p = B := (quad_spec hne).mpr ⟨⟨h₁,h₂,h₃,h₄⟩,rect⟩
    have hu : fromQuad A u = B := (quad_spec hne).mpr ⟨⟨h₃,h₄,h₁,h₂⟩,rev⟩
    refine Eq.trans (congrArg Finset.card ?_) (Finset.card_pair diff)
    ext q
    simp only [mem_filter,quads,mem_univ,true_and,mem_insert,mem_singleton]
    refine ⟨?_,by rintro (rfl|rfl); exact hp; exact hu⟩
    intro hit
    rcases old_location hne hit h₁ h₅ with ⟨hi,ha⟩|⟨hi,ha⟩ <;>
      rcases old_location hne hit h₃ h₇ with ⟨hj,hb⟩|⟨hj,hb⟩
    · exact (ij (hi.trans hj.symm)).elim
    · left
      apply Function.Embedding.ext
      intro x; fin_cases x
      · exact hi.symm
      · exact hj.symm
      · exact ha.symm
      · exact hb.symm
    · right
      apply Function.Embedding.ext
      intro x; fin_cases x
      · exact hj.symm
      · exact hi.symm
      · exact hb.symm
      · exact ha.symm
    · exact (ij (hi.trans hj.symm)).elim
  next hs =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun _ h =>
      hs (from_quad_switch hne (mem_filter.mp h).2)

/-- The three removed arcs identify exactly one unordered triple. -/
theorem unordered_count (hne : A ≠ B) :
    ((triples n).filter (fun s => fromTriple A s = B)).card = triangleCount A B := by
  unfold triangleCount
  split
  next ht =>
    obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩ := ht
    have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at h₁
    have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at h₂
    have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at h₃
    let w : Finset (Fin n) := {i,j,k}
    have card : w.card = 3 := by simp [w,ij,jk,ki.symm]
    have mem : w ∈ triples n := mem_powersetCard.mpr ⟨subset_univ _,card⟩
    have hit : fromTriple A w = B := by
      refine (tri_spec hne).mpr ⟨⟨i,j,k,rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩,?_⟩
      funext x y
      simp only [triFlip,w,mem_insert,mem_singleton]
      split
      · rename_i hxy
        rcases hxy with ⟨rfl|rfl|rfl,rfl|rfl|rfl,hne⟩ <;> simp_all
      · exact he _ _ ‹_›
    refine Eq.trans (congrArg Finset.card ?_) (Finset.card_singleton w)
    ext s
    simp only [mem_filter,mem_singleton]
    refine ⟨?_,by rintro rfl; exact ⟨mem,hit⟩⟩
    rintro ⟨hs,hsb⟩
    have hf := ((tri_spec hne).mp hsb).2
    have inside {x y : Fin n} (ha : A.val x y = true) (hb : B.val x y = false) : x ∈ s := by
      by_contra hn
      rw [← hf] at hb
      simp [triFlip,hn,ha] at hb
    have sub : w ⊆ s := by
      intro x hx
      simp only [w,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact inside h₁ g₁
      · exact inside h₂ g₂
      · exact inside h₃ g₃
    exact (Finset.eq_of_subset_of_card_le sub ((mem_powersetCard.mp hs).2.trans card.symm).le).symm
  next ht =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun _ h =>
      ht (from_triple_triangle hne (mem_filter.mp h).2)

variable {α : Type} (s : Finset α) (f : α → State r c)

/-- Unconditional mass from a proposal branch of weight 1/4.
The empty proposal set contributes its whole mass to staying put. -/
def branch (A B : State r c) : ℝ :=
  if s.card = 0 then (if A = B then 1/4 else 0)
  else (((s.filter fun u => f u = B).card : ℝ) / (4*(s.card:ℝ)))

theorem branch_sum (A : State r c) : (∑ B, branch s f A B) = 1/4 := by
  by_cases hz : s.card = 0
  · simp [branch,hz]
  have ht : (∑ B, ((s.filter fun u => f u = B).card : ℝ)) = s.card := by
    simp_rw [← Finset.sum_boole]
    rw [Finset.sum_comm]
    simp
  have hp : (s.card : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [branch,ite_eq_right hz,div_eq_mul_inv,← Finset.sum_mul,ht]
  field_simp

theorem branch_off {A B : State r c} (hne : A ≠ B) :
    branch s f A B = ((s.filter fun u => f u = B).card : ℝ) / (4*(s.card:ℝ)) := by
  by_cases hz : s.card = 0 <;> simp [branch,hz,hne]

/-- A half hold and two uniform quarter-weight proposal branches. -/
def sample (A B : State r c) : ℝ :=
  (if A = B then 1/2 else 0) +
    branch (quads n) (fromQuad A) A B + branch (triples n) (fromTriple A) A B

theorem sample_row (A : State r c) : (∑ B, sample A B) = 1 := by
  unfold sample
  rw [sum_add_distrib,sum_add_distrib,branch_sum,branch_sum]
  simp
  norm_num

theorem sample_off (hne : A ≠ B) : sample A B = P A B := by
  unfold sample
  rw [branch_off _ _ hne,branch_off _ _ hne,ordered_count hne,unordered_count hne,
    nquads,ntriples]
  simp [P,off,hne,Ne.symm hne]

/-- Equality for every pair, including the diagonal, also when n < 4. -/
theorem sample_eq_kernel (A B : State r c) : sample A B = (chain r c).P A B := by
  change sample A B = P A B
  by_cases h : A = B
  · subst B
    have ea := Finset.sum_erase_add univ (sample A) (mem_univ A)
    have eb := Finset.sum_erase_add univ (P A) (mem_univ A)
    have eq : (∑ B ∈ univ.erase A, sample A B) = ∑ B ∈ univ.erase A, P A B :=
      Finset.sum_congr rfl fun _ h => sample_off (Ne.symm (mem_erase.mp h).1)
    rw [sample_row,eq] at ea
    rw [P_row] at eb
    exact add_left_cancel (ea.trans eb.symm)
  · exact sample_off h

end Q8.Proposal
