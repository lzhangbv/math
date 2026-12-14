import DirectedKTV.OrbitBase

/-!
# From an actual pairing system to an alternating circuit

Row-mate followed by column-mate permutes red cells. Start the orbit at a
red cell of minimum column height in the component. Its first return gives a
simple list of red cells. We use a maximum strictly inside the list to cut
the circuit in two, so tied heights never force a zero length arc.
-/
noncomputable section
namespace Q8.Orbit
open Q8.Repair Q8.Incidence Q8.Assemble Q8.Intervals

variable {n : ℕ} {r c : Margin n} {t : Index r c} {x y : Cell n}

private def change (t : Index r c) (x : Cell n) := H t.fst x.1 x.2 = true
private def red (t : Index r c) (x : Cell n) := change t x ∧ t.fst.1.val x.1 x.2 = true
private def turn (t : Index r c) (x : Cell n) : Cell n := cm t (rm t x)

private theorem change.row (h : change t x) : change t (rm t x) :=
  atCell_mem t (.inl x.1) x.2 h

private theorem change.col (h : change t x) : change t (cm t x) :=
  atCell_mem t (.inr x.2) x.1 h

private theorem change.diff (h : change t x) :
    t.fst.1.val x.1 x.2 ≠ t.fst.2.val x.1 x.2 := by
  change xor (t.fst.1.val x.1 x.2) (t.fst.2.val x.1 x.2) = true at h
  intro he
  rw [he] at h
  cases t.fst.2.val x.1 x.2 <;> simp_all

private theorem change.row_opp (h : change t x) :
    t.fst.1.val (rm t x).1 (rm t x).2 ≠ t.fst.1.val x.1 x.2 :=
  atCell_opp t (.inl x.1) x.2 h

private theorem change.col_opp (h : change t x) :
    t.fst.1.val (cm t x).1 (cm t x).2 ≠ t.fst.1.val x.1 x.2 :=
  atCell_opp t (.inr x.2) x.1 h

private theorem red.blue (h : red t x) :
    t.fst.1.val (rm t x).1 (rm t x).2 = false :=
  Bool.eq_false_of_not_eq_true (fun he => h.1.row_opp (he.trans h.2.symm))

private theorem red.next (h : red t x) : red t (turn t x) :=
  ⟨h.1.row.col, Bool.eq_true_of_not_eq_false
    (fun he => h.1.row.col_opp (he.trans h.blue.symm))⟩

private theorem red.moved (h : red t x) : (turn t x).2 ≠ x.2 := by
  intro he
  have eq : rm t x = x := Prod.ext rfl he
  have ho := h.1.row_opp
  rw [eq] at ho
  exact ho rfl

private theorem minimum_red (hx : change t x) :
    ∃ y, red t y ∧ Reach t x y ∧
      ∀ z, red t z → Reach t x z → c y.2 ≤ c z.2 := by
  classical
  let S := Finset.univ.filter (fun z => red t z ∧ Reach t x z)
  have some : S.Nonempty := by
    by_cases he : t.fst.1.val x.1 x.2 = true
    · exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨hx,he⟩,Reach.refl _ _⟩⟩
    have hm : red t (rm t x) := ⟨hx.row, Bool.eq_true_of_not_eq_false
      (fun h => hx.row_opp (h.trans (Bool.eq_false_of_not_eq_true he).symm))⟩
    exact ⟨rm t x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,Reach.row _ _⟩⟩
  obtain ⟨y,hy,hmin⟩ := Finset.exists_min_image S (fun z => c z.2) some
  obtain ⟨_,hr,ha⟩ := Finset.mem_filter.mp hy
  exact ⟨y,hr,ha,fun z hz h => hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,h⟩)⟩

private theorem first_return (t : Index r c) (y : Cell n) :
    ∃ k : ℕ, 0 < k ∧ (turn t)^[k] y = y ∧
      ∀ i < k, ∀ j < k, (turn t)^[i] y = (turn t)^[j] y → i = j := by
  have inj : Function.Injective (turn t) :=
    (cm_inv t).injective.comp (rm_inv t).injective
  have sub (i j : ℕ) (hle : i < j) (he : (turn t)^[i] y = (turn t)^[j] y) :
      (turn t)^[j-i] y = y := by
    apply inj.iterate i
    rw [← Function.iterate_add_apply,show i + (j-i) = j by omega]
    exact he.symm
  have h : ∃ k : ℕ, 0 < k ∧ (turn t)^[k] y = y := by
    obtain ⟨i,j,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (turn t)^[i] y)
    by_cases hlt : i < j
    · exact ⟨j-i,by omega,sub i j hlt he⟩
    exact ⟨i-j,by omega,sub j i (by omega) he.symm⟩
  refine ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,?_⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact (Nat.find_min h (m := j-i) (by omega) ⟨by omega,sub i j hlt he⟩).elim
  · exact heq
  exact (Nat.find_min h (m := i-j) (by omega) ⟨by omega,sub j i hgt he.symm⟩).elim

private structure Ring (t : Index r c) (x : Cell n) (z : ℕ → Cell n) (k p : ℕ) : Prop where
  cut : 0 < p ∧ p < k
  good : ∀ i, red t (z i)
  adj : ∀ i, z (i+1) = turn t (z i)
  close : z k = z 0
  path : Reach t x (z 0)
  inj : ∀ i < k, ∀ j < k, z i = z j → i = j
  bounds : ∀ i ≤ k, c (z 0).2 ≤ c (z i).2 ∧ c (z i).2 ≤ c (z p).2

private theorem ring_exists (hx : change t x) : ∃ z k p, Ring t x z k p := by
  obtain ⟨y,hr,hy,hmin⟩ := minimum_red hx
  obtain ⟨k,hk,he,hi⟩ := first_return t y
  let z : ℕ → Cell n := fun i => (turn t)^[i] y
  have step (i : ℕ) : z (i+1) = turn t (z i) := Function.iterate_succ_apply' _ _ _
  have good (i : ℕ) : red t (z i) := by
    induction i with
    | zero => exact hr
    | succ i ih => rw [step]; exact ih.next
  have path (i : ℕ) : Reach t x (z i) := by
    induction i with
    | zero => exact hy
    | succ i ih =>
      rw [step]
      exact (ih.trans (Reach.row _ _)).trans (Reach.col _ _)
  have hk' : 1 < k := by
    by_contra hn
    have hk1 : k = 1 := by omega
    subst k
    exact hr.moved (congrArg Prod.snd he)
  let S := (Finset.range k).filter (fun i => 0 < i)
  have some : S.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk', Nat.zero_lt_one⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image S (fun i => c (z i).2) some
  obtain ⟨hpk,hp0⟩ := Finset.mem_filter.mp hp
  refine ⟨z,k,p,⟨hp0, Finset.mem_range.mp hpk⟩,good,step,he,hy,hi,?_⟩
  intro i h
  refine ⟨hmin _ (good i) (path i),?_⟩
  have bound : c (z 0).2 ≤ c (z p).2 := hmin _ (good p) (path p)
  by_cases hlo : i = 0
  · subst i; exact bound
  by_cases hhi : i = k
  · subst i
    rw [show z k = z 0 from he]
    exact bound
  exact hm i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩)

variable {z : ℕ → Cell n} {k p : ℕ}

private theorem Ring.cover (h : Ring t x z k p) (y : Cell n) :
    Reach t x y ↔ ∃ i < k, y = z i ∨ y = rm t (z i) := by
  have hk := h.cut
  let S := fun w => ∃ i < k, w = z i ∨ w = rm t (z i)
  have row (w) (hw : S w) : S (rm t w) := by
    obtain ⟨i,hi,rfl|rfl⟩ := hw
    · exact ⟨i,hi,.inr rfl⟩
    · exact ⟨i,hi,.inl (rm_inv _ _)⟩
  have back (i) : cm t (z (i+1)) = rm t (z i) := by
    rw [h.adj,turn,cm_inv]
  have col (w) (hw : S w) : S (cm t w) := by
    obtain ⟨i,hi,rfl|rfl⟩ := hw
    · cases i with
      | zero =>
        refine ⟨k-1,by omega,.inr ?_⟩
        have g := back (k-1)
        rw [show k-1+1=k by omega, h.close] at g
        exact g
      | succ i => exact ⟨i,by omega,.inr (back i)⟩
    · by_cases hs : i+1 = k
      · exact ⟨0,by omega,.inl ((h.adj i).symm.trans (by rw [hs,h.close]))⟩
      exact ⟨i+1,by omega,.inl (h.adj i).symm⟩
  constructor
  · intro hy
    exact (h.path.symm.trans hy) S row col ⟨0,by omega,.inl rfl⟩
  · rintro ⟨i,_,he⟩
    have path (j : ℕ) : Reach t x (z j) := by
      induction j with
      | zero => exact h.path
      | succ j ih =>
        rw [h.adj]
        exact (ih.trans (Reach.row _ _)).trans (Reach.col _ _)
    rcases he with rfl|rfl
    · exact path _
    exact (path i).trans (Reach.row _ _)

/-- A step of the red-cell orbit, with its two cells in one row. -/
private def chunk (z : ℕ → Cell n) (i : ℕ) : Step n :=
  ⟨(z i).1,(z i).2,(z (i+1)).2⟩

private theorem Ring.valid (h : Ring t x z k p) (i : ℕ) :
    Valid t.fst.1.val t.fst.2.val t.fst.1.val (chunk z i) := by
  let y := rm t (z i)
  have hg := h.good i
  have hb := hg.blue
  have diff := hg.1.row.diff
  have off : y.1 ≠ y.2 := by
    intro he
    have hd : t.fst.1.val y.1 y.2 ≠ t.fst.2.val y.1 y.2 := diff
    rw [he,t.fst.1.property.diag,t.fst.2.property.diag] at hd
    exact hd rfl
  rw [chunk,h.adj]
  exact ⟨off,hg.2,hb,hg.1.diff,diff⟩

private theorem Ring.touch (h : Ring t x z k p) (i : ℕ) (a b : Fin n) :
    (chunk z i).touches a b ↔ (a,b) = z i ∨ (a,b) = rm t (z i) := by
  rw [chunk,h.adj]
  simp only [Step.touches,Prod.ext_iff, turn, cm, rm]
  exact and_or_left

private theorem Ring.apart (h : Ring t x z k p)
    {i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    Apart (chunk z i) (chunk z j) := by
  intro a b ha hb
  have sc {l m : ℕ} (he : z l = rm t (z m)) : False := by
    have hr := (h.good l).2
    rw [he,(h.good m).blue] at hr
    contradiction
  rcases (h.touch i a b).mp ha with h₁|h₁ <;>
    rcases (h.touch j a b).mp hb with h₂|h₂
  · exact hne (h.inj i hi j hj (h₁.symm.trans h₂))
  · exact sc (h₁.symm.trans h₂)
  · exact sc (h₂.symm.trans h₁)
  · exact hne (h.inj i hi j hj ((rm_inv t).injective (h₁.symm.trans h₂)))

private def readArc (z : ℕ → Cell n) (k p : ℕ) : Arc n where
  p := p
  q := k-p
  a i := (z i).2
  b j := (z (k-j)).2
  u i := (z i).1
  v j := (z (k-(j+1))).1

private theorem Ring.forward (_h : Ring t x z k p) (i : ℕ) :
    (readArc z k p).S i = chunk z i := rfl

private theorem Ring.backward (h : Ring t x z k p) (j : ℕ) (hj : j < k-p) :
    (readArc z k p).T j = chunk z (k-(j+1)) := by
  have := h.cut
  simp only [Arc.T,bwd,readArc,chunk]
  rw [show k-(j+1)+1=k-j by omega]

private theorem Ring.arc (h : Ring t x z k p) :
    ValidArc t.fst.1.val t.fst.2.val c (readArc z k p) := by
  have hk := h.cut
  have he : k-(k-p) = p := by omega
  refine ⟨hk.1,show 0 < k-p by omega,?_,?_,?_,?_,?_⟩
  · exact congrArg Prod.snd h.close.symm
  · simp only [readArc,he]
  · intro i hi
    change i ≤ p at hi
    exact h.bounds i (by omega)
  · intro j hj
    simp only [readArc,he,Nat.sub_zero]
    rw [h.close]
    exact h.bounds (k-j) (by omega)
  constructor
  · intro i _
    exact h.valid i
  · intro j hj
    rw [h.backward j hj]
    exact h.valid _
  · intro i hi j hj
    change i < p at hi
    exact h.apart (by omega) (by omega) (by omega)
  · intro i hi j hj
    change i < k-p at hi
    rw [h.backward i hi,h.backward j (by omega)]
    exact h.apart (by omega) (by omega) (by omega)
  · intro i hi j hj
    change i < p at hi
    change j < k-p at hj
    rw [h.backward j hj,h.forward]
    exact h.apart (by omega) (by omega) (by omega)

private theorem Ring.used (h : Ring t x z k p) (a b : Fin n) :
    (readArc z k p).used a b ↔ Reach t x (a,b) := by
  have hk := h.cut
  rw [h.cover]
  constructor
  · rintro (⟨i,hi,hu⟩|⟨j,hj,hu⟩)
    · change i < p at hi
      exact ⟨i,by omega,(h.touch i a b).mp hu⟩
    · change j < k-p at hj
      rw [h.backward j hj] at hu
      exact ⟨k-(j+1),by omega,(h.touch _ a b).mp hu⟩
  · rintro ⟨i,hi,hu⟩
    by_cases hp : i < p
    · exact Or.inl ⟨i,hp,(h.touch _ a b).mpr hu⟩
    have hj : k-(i+1) < k-p := by omega
    refine Or.inr ⟨k-(i+1),hj,?_⟩
    rw [h.backward _ hj,show k-(k-(i+1)+1)=i by omega]
    exact (h.touch _ a b).mpr hu

private theorem Ring.linked (h : Ring t x z k p) : Linked t (readArc z k p) := by
  have hk := h.cut
  have row (i : ℕ) : rm t ((z i).1,(z i).2) = ((z i).1,(z (i+1)).2) :=
    Prod.ext rfl (show (turn t (z i)).2 = (z (i+1)).2 from congrArg Prod.snd (h.adj i).symm)
  have col (i : ℕ) : cm t ((z i).1,(z (i+1)).2) = z (i+1) := by
    rw [← row]
    exact (h.adj i).symm
  have rev (i : ℕ) : cm t (z (i+1)) = ((z i).1,(z (i+1)).2) := by
    exact (congrArg (cm t) (col i).symm).trans (cm_inv _ _)
  constructor
  · intro i _
    exact row i
  · intro j hj
    change j < k-p at hj
    simp only [readArc]
    have g := row (k-(j+1))
    rw [show k-(j+1)+1=k-j by omega] at g
    exact g
  · intro i _
    exact col i
  · intro j hj
    change j+1 < k-p at hj
    simp only [readArc]
    have g := rev (k-(j+1+1))
    rw [show k-(j+1+1)+1=k-(j+1) by omega] at g
    exact g
  · simp only [readArc,Nat.sub_zero,Prod.mk.eta]
    have g := rev (k-1)
    rw [show k-1+1=k by omega] at g
    rw [← h.close]
    exact g
  · simp only [readArc]
    rw [show k-(k-p-1+1)=p by omega,show k-(k-p)=p by omega]
    have g := col (p-1)
    rw [show p-1+1=p by omega] at g
    exact g

/-- One complete paired component through any starting difference cell.
Both arc lengths are positive. All row and column mate equalities, the
extremality conditions, and coverage of exactly the component are certified. -/
theorem orbit_arc (t : Index r c) (x : Cell n) (hx : H t.fst x.1 x.2 = true) :
    ∃ d : Arc n, ValidArc t.fst.1.val t.fst.2.val c d ∧
      (∀ i j, d.used i j ↔ Reach t x (i,j)) ∧ Linked t d := by
  obtain ⟨z,k,p,h⟩ := ring_exists (t := t) (x := x) hx
  exact ⟨readArc z k p,h.arc,h.used,h.linked⟩
end Q8.Orbit
end
