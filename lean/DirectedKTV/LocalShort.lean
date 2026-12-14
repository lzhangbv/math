import DirectedKTV.Moves

/-!
# Short connectors in the zero-diagonal host

A distance-decreasing switch can be taken from either end. If neither end
allows one, each three-edge alternating path has a shortcut in the difference
or hits the diagonal. This eliminates 4- and 8-cycles, and forces a 6-cycle
to be an induced triangle. Five distinct affected rows need at least ten
differences, so these cases exhaust the distance-eight ball.
-/
namespace Q8.LocalShort
open Q8.Repair Q8.Moves

variable {n : ℕ} {A B : Table n} {r c : Margin n}
variable {i j k l t a b d e : Fin n}

private theorem sum_single (i : Fin n) (m : ℕ) :
    (∑ x : Fin n, if x = i then m else 0) = m := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

private theorem transfer (B : Table n) (ha : A i a = true) (hb : A i b = false)
    (hib : i ≠ b) :
    ((∀ x, A x x = false) → ∀ x, move A i a b x x = false) ∧
    (∀ x, row (move A i a b) x = row A x) ∧
    (∀ y, col (move A i a b) y + hit a y = col A y + hit b y) ∧
    ham (move A i a b) A = 2 ∧
    ham (move A i a b) B + mismatch true (B i a) + mismatch false (B i b) =
    ham A B + mismatch false (B i a) + mismatch true (B i b) := by
  have hab : a ≠ b := by rintro rfl; simp [ha] at hb
  refine ⟨?_, ?_, ?_, move_ham hab ha hb, ?_⟩
  · intro h x
    by_cases hx : x = i
    · subst x
      simp [move, hib, h]
    · simp [move, hx, h]
  · intro x
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun y _ => move_cell hab ha hb x y)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, sum_hit] at h
    exact Nat.add_right_cancel h
  · intro y
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun x _ => move_cell hab ha hb x y)
    simp only [Finset.sum_add_distrib, sum_single] at h
    exact h
  · have per (x y : Fin n) :
        mismatch (move A i a b x y) (B x y) +
          (if x = i then if y = a then mismatch true (B i a) else 0 else 0) +
          (if x = i then if y = b then mismatch false (B i b) else 0 else 0) =
        mismatch (A x y) (B x y) +
          (if x = i then if y = a then mismatch false (B i a) else 0 else 0) +
          (if x = i then if y = b then mismatch true (B i b) else 0 else 0) := by
      by_cases hx : x = i
      · subst x
        by_cases ya : y = a
        · subst y
          simp [move, ha, hab, Nat.add_comm]
        by_cases yb : y = b
        · subst y
          simp [move, hb, ya, Nat.add_comm]
        simp [move, ya, yb]
      simp [move, hx]
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ =>
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => per x y))
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, sum_single,
      Finset.sum_const_zero] at h
    exact h


def Within (R C : Fin n → Prop) (A B : Table n) :=
  ∀ i j, A i j ≠ B i j → R i ∧ C j
variable {R S : Fin n → Prop}
theorem Within.sym (h : Within R S A B) : Within R S B A :=
  fun i j hn => h i j (Ne.symm hn)
theorem Within.refl (R S : Fin n → Prop) (A : Table n) : Within R S A A :=
  fun _ _ h => False.elim (h rfl)
theorem Within.trans {C : Table n} (h : Within R S A B) (g : Within R S B C) :
    Within R S A C := by
  intro i j ne
  by_cases e : A i j = B i j
  · exact g i j (e ▸ ne)
  exact h i j e

def Stays (A B C : Table n) :=
  ∀ {R S : Fin n → Prop}, Within R S A B → Within R S A C
private def Loss (A B : Table n) (i a : Fin n) : Prop :=
  A i a = true ∧ B i a = false

private theorem Loss.not_rev (h : Loss A B i a) (g : Loss B A i a) : False := by
  exact Bool.false_ne_true (g.2.symm.trans h.1)

private theorem Loss.off (h : Loss A B i a) (ha : Exact r c A) : i ≠ a := by
  rintro rfl
  exact Bool.false_ne_true ((ha.diag i).symm.trans h.1)

private def Progress (r c : Margin n) (A B : Table n) : Prop :=
  ∃ C, Exact r c C ∧ Legal A C ∧
    ((ham A C ≤ 4 ∧ ham C B + 2 ≤ ham A B) ∨ ham C B + 6 ≤ ham A B) ∧ Stays A B C

private theorem switch_progress (hA : Exact r c A) (hB : Exact r c B)
    (hia : A i a = true) (h₀ : A i b = false)
    (hja : Loss B A j a) (hjb : Loss A B j b)
    (hib : i ≠ b) (hfix : B i a = false ∨ B i b = true) :
    Progress r c A B := by
  have hij : i ≠ j := by rintro rfl; exact Bool.false_ne_true (hja.2.symm.trans hia)
  have hab : a ≠ b := by rintro rfl; exact hjb.not_rev hja
  let D := move A i a b
  let C := move D j b a
  have hdjb : D j b = true := by simp [D, move, Ne.symm hij, hjb.1]
  have hdja : D j a = false := by simp [D, move, Ne.symm hij, hja.2]
  have hja' : j ≠ a := hja.off hB
  obtain ⟨dD,rD,cD,wD,mD⟩ := transfer B hia h₀ hib
  obtain ⟨dC,rC,cC,wC,mC⟩ := transfer B hdjb hdja hja'
  refine ⟨C, ⟨dC (dD hA.diag), fun x => (rC x).trans ((rD x).trans (hA.rows x)), ?_⟩,
    Or.inl ⟨i,j,a,b,hia,h₀,hjb.1,hja.2,?_,?_,?_,?_,?_⟩, Or.inl ⟨?_,?_⟩,?_⟩
  · intro y
    have h := cD y
    have g := cC y
    change col (move D j b a) y = c y
    change col D y + _ = _ at h
    rw [hA.cols] at h
    omega
  · simp [C, D, move, hij]
  · simp [C, D, move, hij, Ne.symm hab]
  · simp [C, move]
  · simp [C, move, hab]
  · intro x y hn
    by_cases hx : x = i ∨ x = j
    · have hy : y ≠ a ∧ y ≠ b := not_or.mp (fun h => hn ⟨hx,h⟩)
      simp [C,D,move,hy.1,hy.2]
    have hx' := not_or.mp hx
    simp [C,D,move,hx'.1,hx'.2]
  · rw [ham_symm]
    have h := ham_tri C D A
    change ham C D = 2 at wC
    change ham D A = 2 at wD
    omega
  · change ham D B + _ + _ = _ at mD
    change ham C B + _ + _ = _ at mC
    cases he : B i b <;> cases hf : B i a <;>
      simp [hja.1,hjb.2,he,hf,mismatch] at mD mC hfix <;> omega

  · intro R S h x y ne
    have h₁ := h j a (by simp [hja.1,hja.2])
    have h₂ := h j b (by simp [hjb.1,hjb.2])
    have ri : R i := hfix.elim (fun g => (h i a (by simp [hia,g])).1)
      (fun g => (h i b (by simp [h₀,g])).1)
    have hx : x = i ∨ x = j := by
      by_contra! nn
      exact ne (by simp [C,D,move,nn.1,nn.2])
    have hy : y = a ∨ y = b := by
      by_contra! nn
      exact ne (by simp [C,D,move,nn.1,nn.2])
    exact ⟨hx.elim (fun e => e.symm ▸ ri) (fun e => e.symm ▸ h₁.1),
           hy.elim (fun e => e.symm ▸ h₁.2) (fun e => e.symm ▸ h₂.2)⟩

private theorem tri_progress (hA : Exact r c A) (hB : Exact r c B)
    (hij : Loss A B i j) (hjk : Loss A B j k) (hki : Loss A B k i)
    (hik : Loss B A i k) (hkj : Loss B A k j) (hji : Loss B A j i) :
    Progress r c A B := by
  have ij := hij.off hA
  have jk := hjk.off hA
  have ki := hki.off hA
  let D := move A i j k
  let E := move D j k i
  let C := move E k i j
  have hdjk : D j k = true := by simp [D,move,Ne.symm ij,hjk.1]
  have hdji : D j i = false := by simp [D,move,Ne.symm ij,hji.2]
  have heki : E k i = true := by simp [E,D,move,Ne.symm jk,ki,hki.1]
  have hekj : E k j = false := by simp [E,D,move,Ne.symm jk,ki,hkj.2]
  obtain ⟨dD,rD,cD,_,mD⟩ := transfer B hij.1 hik.2 (hik.off hB)
  obtain ⟨dE,rE,cE,_,mE⟩ := transfer B hdjk hdji (hji.off hB)
  obtain ⟨dC,rC,cC,_,mC⟩ := transfer B heki hekj (hkj.off hB)
  refine ⟨C, ⟨dC (dE (dD hA.diag)), ?_, ?_⟩,
    Or.inr ⟨i,j,k,hij.1,hjk.1,hki.1,hik.2,hkj.2,hji.2,?_,?_,?_,?_,?_,?_,?_⟩,
    Or.inr ?_,?_⟩
  · intro x
    exact (rC x).trans ((rE x).trans ((rD x).trans (hA.rows x)))
  · intro y
    have d := cD y
    have e := cE y
    have f := cC y
    change col D y + _ = _ at d
    change col E y + _ = _ at e
    change col C y + _ = _ at f
    rw [hA.cols] at d
    omega
  · simp [C,E,D,move,ij,Ne.symm ki]
  · simp [C,E,move,jk]
  · simp [C,move]
  · simp [C,E,D,move,ij,Ne.symm ki,Ne.symm jk]
  · simp [C,move,Ne.symm ij]
  · simp [C,E,move,jk,Ne.symm ki]
  · intro x y hn
    by_cases hxy : x = y
    · subst y
      exact (hA.diag x).trans ((dC (dE (dD hA.diag)) x).symm)
    by_cases hx : x = i ∨ x = j ∨ x = k
    · have hy : ¬ (y = i ∨ y = j ∨ y = k) := fun h => hn ⟨hx,h,hxy⟩
      obtain ⟨yi,yj,yk⟩ := (show y ≠ i ∧ y ≠ j ∧ y ≠ k by simpa [not_or] using hy)
      simp [C,E,D,move,yi,yj,yk]
    obtain ⟨xi,xj,xk⟩ := (show x ≠ i ∧ x ≠ j ∧ x ≠ k by simpa [not_or] using hx)
    simp [C,E,D,move,xi,xj,xk]
  · change ham D B + _ + _ = _ at mD
    change ham E B + _ + _ = _ at mE
    change ham C B + _ + _ = _ at mC
    simp [hij.2,hjk.2,hki.2,hik.1,hkj.1,hji.1,mismatch] at mD mE mC
    omega

  · intro R S h x y ne
    have h₁ := h i j (by simp [hij.1,hij.2])
    have h₂ := h j k (by simp [hjk.1,hjk.2])
    have h₃ := h k i (by simp [hki.1,hki.2])
    have hx : x = i ∨ x = j ∨ x = k := by
      by_contra! nn
      exact ne (by simp [C,E,D,move,nn.1,nn.2.1,nn.2.2])
    have hy : y = i ∨ y = j ∨ y = k := by
      by_contra! nn
      exact ne (by simp [C,E,D,move,nn.1,nn.2.1,nn.2.2])
    constructor
    · rcases hx with rfl|rfl|rfl <;> first | exact h₁.1 | exact h₂.1 | exact h₃.1
    · rcases hy with rfl|rfl|rfl <;> first | exact h₁.2 | exact h₂.2 | exact h₃.2

private structure Stuck (r c : Margin n) (A B : Table n) : Prop where
  src : Exact r c A
  dst : Exact r c B
  left : ¬ Progress r c A B
  right : ¬ Progress r c B A

private theorem Stuck.rev (h : Stuck r c A B) : Stuck r c B A :=
  ⟨h.dst,h.src,h.right,h.left⟩

/-- If the chord is allowed and does not itself run forward, a switch is
available from at least one end of the desired path. -/
private theorem Stuck.shortcut (h : Stuck r c A B) (x : Loss A B i a)
    (y : Loss B A j a) (z : Loss A B j b) (hib : i ≠ b) : Loss A B i b := by
  constructor
  · apply Bool.eq_true_of_not_eq_false
    exact fun he => h.left (switch_progress h.src h.dst x.1 he y z hib (Or.inl x.2))
  · apply Bool.eq_false_of_not_eq_true
    exact fun he => h.right (switch_progress h.dst h.src he x.2 z y
      (x.off h.src) (Or.inr x.1))

private theorem Stuck.four (h : Stuck r c A B) (x : Loss A B i a)
    (y : Loss B A j a) (z : Loss A B j b) (w : Loss B A i b) : False :=
  (h.shortcut x y z (w.off h.dst)).not_rev w

private theorem Stuck.forbidden (h : Stuck r c A B) (x : Loss A B i a)
    (y : Loss B A j a) (z : Loss A B j b)
    (u : Loss B A k b) (v : Loss A B k d) (w : Loss B A i d) : i = b := by
  by_contra hi
  exact h.four (h.shortcut x y z hi) u v w

private theorem Stuck.six (h : Stuck r c A B) (x : Loss A B i a)
    (y : Loss B A j a) (z : Loss A B j b)
    (u : Loss B A k b) (v : Loss A B k d) (w : Loss B A i d) : False := by
  have ib := h.forbidden x y z u v w
  have jd := h.forbidden z u v w x y
  have ka := h.forbidden v w x y z u
  subst b d a
  exact h.left (tri_progress h.src h.dst x v z w y u)

private theorem Stuck.eight (h : Stuck r c A B) (x : Loss A B i a)
    (y : Loss B A j a) (z : Loss A B j b)
    (u : Loss B A k b) (v : Loss A B k d) (w : Loss B A l d)
    (s : Loss A B l e) (p : Loss B A i e) : False := by
  by_cases hi : i = b
  · have hid : i ≠ d := by
      intro he
      rw [← hi,he] at u
      exact v.not_rev u
    exact h.rev.six (h.rev.shortcut p s w hid) v u z y x
  exact h.six (h.shortcut x y z hi) u v w s p

private theorem opposite {f g : Fin n → Bool}
    (he : (∑ x, (f x).toNat) = ∑ x, (g x).toNat)
    (hx : f a = true) (hy : g a = false) :
    ∃ b, g b = true ∧ f b = false := by
  by_contra hn
  apply (Nat.ne_of_lt (show (∑ x, (g x).toNat) < ∑ x, (f x).toNat from ?_)) he.symm
  apply Finset.sum_lt_sum
  · intro y _
    cases hg : g y <;> cases hf : f y
    · exact Nat.le_refl _
    · exact Nat.zero_le _
    · exact (hn ⟨y,hg,hf⟩).elim
    · exact Nat.le_refl _
  exact ⟨a,Finset.mem_univ _,by simp [hx,hy]⟩

private theorem step_row (hA : Exact r c A) (hB : Exact r c B)
    (x : Loss A B i a) : ∃ b, Loss B A i b :=
  opposite (f := A i) (g := B i) ((hA.rows i).trans (hB.rows i).symm) x.1 x.2

private theorem step_col (hA : Exact r c A) (hB : Exact r c B)
    (x : Loss A B i a) : ∃ j, Loss B A j a :=
  opposite (f := fun y => A y a) (g := fun y => B y a)
    ((hA.cols a).trans (hB.cols a).symm) x.1 x.2

private theorem begin_walk (hA : Exact r c A) (hB : Exact r c B) (hne : A ≠ B) :
    ∃ i a, Loss A B i a := by
  by_contra hn
  apply hne
  funext i a
  cases ha : A i a <;> cases hb : B i a
  · rfl
  · obtain ⟨b,h⟩ := step_row hB hA (i := i) (a := a) ⟨hb,ha⟩
    exact (hn ⟨i,b,h⟩).elim
  · exact (hn ⟨i,a,ha,hb⟩).elim
  · rfl

private def rd (A B : Table n) (i : Fin n) :=
  ∑ y, mismatch (A i y) (B i y)

private theorem row_two (hA : Exact r c A) (hB : Exact r c B)
    (x : Loss A B i a) : 2 ≤ rd A B i := by
  obtain ⟨b,y⟩ := step_row hA hB x
  have hab : a ≠ b := by rintro rfl; exact x.not_rev y
  have h := Finset.sum_le_univ_sum_of_nonneg (s := {a,b})
    (f := fun z => mismatch (A i z) (B i z)) (fun _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at h
  simpa only [rd,x.1,x.2,y.1,y.2,show mismatch true false = 1 from rfl,
    show mismatch false true = 1 from rfl] using h

private theorem distinct_min (hA : Exact r c A) (hB : Exact r c B)
    (hne : A ≠ B) : 4 ≤ ham A B := by
  obtain ⟨i,a,x⟩ := begin_walk hA hB hne
  obtain ⟨j,y⟩ := step_col hA hB x
  obtain ⟨b,z⟩ := step_row hB hA y
  have ij : i ≠ j := by rintro rfl; exact x.not_rev y
  have h := Finset.sum_le_univ_sum_of_nonneg (s := {i,j}) (f := rd A B)
    (fun _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using ij), Finset.sum_singleton] at h
  exact (Nat.add_le_add (row_two hA hB x) (row_two hA hB z)).trans h

private theorem Stuck.large (h : Stuck r c A B) (hne : A ≠ B) :
    10 ≤ ham A B := by
  obtain ⟨i,a,x⟩ := begin_walk h.src h.dst hne
  obtain ⟨j,y⟩ := step_col h.src h.dst x
  obtain ⟨b,z⟩ := step_row h.dst h.src y
  obtain ⟨k,u⟩ := step_col h.src h.dst z
  obtain ⟨d,v⟩ := step_row h.dst h.src u
  obtain ⟨l,w⟩ := step_col h.src h.dst v
  obtain ⟨e,s⟩ := step_row h.dst h.src w
  obtain ⟨t,p⟩ := step_col h.src h.dst s
  obtain ⟨f,q⟩ := step_row h.dst h.src p
  have ij : i ≠ j := by rintro rfl; exact x.not_rev y
  have ik : i ≠ k := by rintro rfl; exact h.four x y z u
  have il : i ≠ l := by rintro rfl; exact h.six x y z u v w
  have it : i ≠ t := by rintro rfl; exact h.eight x y z u v w s p
  have jk : j ≠ k := by rintro rfl; exact z.not_rev u
  have jl : j ≠ l := by rintro rfl; exact h.four z u v w
  have jt : j ≠ t := by rintro rfl; exact h.six z u v w s p
  have kl : k ≠ l := by rintro rfl; exact v.not_rev w
  have kt : k ≠ t := by rintro rfl; exact h.four v w s p
  have lt : l ≠ t := by rintro rfl; exact s.not_rev p
  have bound := Finset.sum_le_univ_sum_of_nonneg (s := {i,j,k,l,t}) (f := rd A B)
    (fun _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp [ij,ik,il,it]), Finset.sum_insert (by simp [jk,jl,jt]),
      Finset.sum_insert (by simp [kl,kt]), Finset.sum_insert (by simp [lt]),
      Finset.sum_singleton] at bound
  have h₁ := row_two h.src h.dst x
  have h₂ := row_two h.src h.dst z
  have h₃ := row_two h.src h.dst v
  have h₄ := row_two h.src h.dst s
  have h₅ := row_two h.src h.dst q
  change 10 ≤ ∑ y, rd A B y
  omega

private def Adj (A B : Table n) : Prop := A = B ∨ Legal A B

private theorem Adj.rev (h : Adj A B) : Adj B A := h.imp Eq.symm Legal.symm

/-- Either both endpoints already form a link, or one side admits a
four-cell move reducing the remaining distance by at least two. -/
private def First (r c : Margin n) (A B : Table n) : Prop :=
  ∃ C, Exact r c C ∧ Adj A C ∧ ham A C ≤ 4 ∧ ham C B + 2 ≤ ham A B ∧ Stays A B C

private theorem Progress.reduce (hB : Exact r c B)
    (hd : ham A B ≤ 8) (h : Progress r c A B) :
    Adj A B ∨ First r c A B := by
  obtain ⟨C,hC,ac,(⟨small,red⟩|red),stay⟩ := h
  · exact Or.inr ⟨C,hC,Or.inr ac,small,red,stay⟩
  have he : C = B := by
    by_contra hn
    have low := distinct_min hC hB hn
    omega
  subst C
  exact Or.inl (Or.inr ac)

private theorem reduce (hA : Exact r c A) (hB : Exact r c B)
    (hd : ham A B ≤ 8) :
    Adj A B ∨ First r c A B ∨ First r c B A := by
  by_cases he : A = B
  · exact Or.inl (Or.inl he)
  by_cases left : Progress r c A B
  · exact (left.reduce hB hd).imp_right Or.inl
  by_cases right : Progress r c B A
  · rw [ham_symm] at hd
    exact (right.reduce hA hd).imp Adj.rev Or.inr
  have bound := Stuck.large ⟨hA,hB,left,right⟩ he
  omega

private theorem First.endpt (hB : Exact r c B)
    (hd : ham A B ≤ 4) (h : First r c A B) : Adj A B := by
  obtain ⟨C,hC,ac,_,red,_⟩ := h
  have he : C = B := by
    by_contra hn
    have low := distinct_min hC hB hn
    omega
  subst C
  exact ac

private theorem near_four (hA : Exact r c A) (hB : Exact r c B)
    (hd : ham A B ≤ 4) : Adj A B := by
  rcases reduce hA hB (by omega) with ad|left|right
  · exact ad
  · exact left.endpt hB hd
  rw [ham_symm] at hd
  exact (right.endpt hA hd).rev


private theorem near_six (hA : Exact r c A) (hB : Exact r c B)
    (hd : ham A B ≤ 6) (w : Within R S A B) :
    ∃ C, Exact r c C ∧ Adj A C ∧ Adj C B ∧ Within R S A C := by
  rcases reduce hA hB (by omega) with ad|⟨C,hC,ac,_,red,stay⟩|⟨C,hC,bc,_,red,stay⟩
  · exact ⟨A,hA,Or.inl rfl,ad,Within.refl _ _ _⟩
  · exact ⟨C,hC,ac,near_four hC hB (by omega),stay w⟩
  rw [ham_symm B A, ham_symm C A] at red
  exact ⟨C,hC,near_four hA hC (by omega),bc.rev,w.trans (stay w.sym)⟩

theorem connector (hA : Exact r c A) (hB : Exact r c B) (hd : ham A B ≤ 8)
    (w : Within R S A B) :
    ∃ U V, Exact r c U ∧ Exact r c V ∧
      (A = U ∨ Legal A U) ∧ (U = V ∨ Legal U V) ∧ (V = B ∨ Legal V B) ∧
      Within R S A U ∧ Within R S A V := by
  rcases reduce hA hB hd with ad|⟨C,hC,ac,_,red,stay⟩|⟨C,hC,bc,_,red,stay⟩
  · exact ⟨A,A,hA,hA,Or.inl rfl,Or.inl rfl,ad,Within.refl _ _ _,Within.refl _ _ _⟩
  · obtain ⟨D,hD,cd,db,wd⟩ := near_six hC hB (by omega) ((stay w).sym.trans w)
    exact ⟨C,D,hC,hD,ac,cd,db,stay w,(stay w).trans wd⟩
  rw [ham_symm B A, ham_symm C A] at red
  obtain ⟨D,hD,ad,dc,wd⟩ := near_six hA hC (by omega) (w.trans (stay w.sym))
  exact ⟨D,C,hD,hC,ad,dc,bc.rev,wd,w.trans (stay w.sym)⟩
end Q8.LocalShort

/- Rev1 exports the distance-six specialization used for a single leg. -/
namespace Q8.LocalShort
open Q8.Repair Q8.Moves
theorem leg_connector {n : ℕ} {A B : Table n} {r c : Margin n} {R S : Fin n → Prop}
    (hA : Exact r c A) (hB : Exact r c B) (hd : ham A B ≤ 6) (w : Within R S A B) :
    (A = B ∨ Legal A B) ∨
    ∃ C, Exact r c C ∧ (A = C ∨ Legal A C) ∧ (C = B ∨ Legal C B) ∧
      ham A C ≤ 4 ∧ ham C B ≤ 4 ∧ Within R S A C := by
  rcases reduce hA hB (by omega) with ad|⟨C,hC,ac,sm,red,stay⟩|⟨C,hC,bc,sm,red,stay⟩
  · exact .inl ad
  · exact .inr ⟨C,hC,ac,near_four hC hB (by omega),sm,by omega,stay w⟩
  rw [ham_symm B A, ham_symm C A] at red
  rw [ham_symm] at sm
  exact .inr ⟨C,hC,near_four hA hC (by omega),bc.rev,by omega,sm,w.trans (stay w.sym)⟩
end Q8.LocalShort
