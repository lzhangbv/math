import DirectedKTV.WUChange

/-! Splitting the six distinct labels at the distinguished chord. -/
noncomputable section
namespace Undir.Rev
open Q8.Repair (Margin Table ham ham_tri ham_symm)
open Q8.Kernel Q8.Proposal Undir.Project Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : Table n} {s x y z r t : Fin n} {X Y : State d}

theorem commute (s x y r u v : Fin n) (A : Table n) :
    flip s x y (flip r u v A) = flip r u v (flip s x y A) := by
  funext i j
  simp only [flip]; split <;> split <;> simp

theorem cyclic (sx : s ≠ x) (sy : s ≠ y) (sz : s ≠ z) (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) (A : Table n) :
    flip s z y (flip s x z A) = flip s x y A := by
  funext i j
  simp only [flip,area]
  cases A i j <;> grind (splits := 20)

def sq (s r x y : Fin n) (A : Table n) := flip s x y (flip r x y A)

theorem comm (s r t x y z : Fin n) (A : Table n) :
    sq s r x y (sq s t z y A) = sq s t z y (sq s r x y A) := by
  unfold sq
  rw [commute r x y s z y,commute r x y t z y,
      commute s x y s z y,commute s x y t z y]

@[simp] theorem twice (s r x y : Fin n) (A : Table n) :
    sq s r x y (sq s r x y A) = A := by
  unfold sq; rw [commute r x y s x y,inverse,inverse]

private theorem exact_square (sr : s ≠ r) (sx : s ≠ x) (sy : s ≠ y) (rx : r ≠ x)
    (ry : r ≠ y) (xy : x ≠ y) (a : X.val s x = true) (b : X.val s y = false)
    (c : X.val r y = true) (e : X.val r x = false) :
    Exact d (sq s r x y X.val) := by
  let q := quad s r x y sr sx sy rx ry xy
  have h : readyQ X.val q := ⟨a,b,c,e⟩
  have E : sq s r x y X.val = toggle q X.val := by
    funext i j
    have p : Across q i j ↔
        (i = s ∨ i = r) ∧ (j = x ∨ j = y) ∨ (j = s ∨ j = r) ∧ (i = x ∨ i = y) := Iff.rfl
    simp only [toggle,p,sq,flip,area]
    grind
  rw [E]
  exact exact_toggle h

theorem exact_four (sr : s ≠ r) (sx : s ≠ x) (sy : s ≠ y) (rx : r ≠ x)
    (ry : r ≠ y) (xy : x ≠ y) {h : Bool} (a : X.val s x = h) (b : X.val s y = !h)
    (c : X.val r y = h) (e : X.val r x = !h) :
    Exact d (sq s r x y X.val) := by
  cases h
  · have eq : sq s r y x X.val = sq s r x y X.val := by unfold sq; rw [flip_swap s,flip_swap r]
    rw [←eq]
    exact exact_square sr sy sx ry rx xy.symm b a e c
  exact exact_square sr sx sy rx ry xy a b c e

theorem at_flip {C : Table n} (xy : x ≠ y) (e : X.val = flip s x y C) :
    At C x y s X := by
  refine ⟨fun h => (xy h).elim,?_⟩
  intro i j ne
  by_contra hg
  exact ne (by rw [e,flip,ite_eq_right (show ¬area s x y i j from hg)])

theorem at_bound {C D : Table n} (e : D = flip s x y C) :
    ham C D ≤ 4 := by
  let ind (i j : Fin n) := Q8.Repair.hit s i * (Q8.Repair.hit x j + Q8.Repair.hit y j)
  have bound (i j : Fin n) : Q8.Repair.mismatch (C i j) (D i j) ≤ ind i j + ind j i := by
    unfold Q8.Repair.mismatch
    by_cases t : C i j = D i j
    · simp [t]
    have h : area s x y i j := by by_contra hn; exact t (by simp [e,flip,hn])
    rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      simp only [ind,Q8.Repair.hit,ite_true,ite_eq_right t,one_mul] <;> omega
  have total : (∑ i, ∑ j, ind i j) = 2 := by
    simp only [ind,← mul_sum,sum_add_distrib,Q8.Repair.sum_hit,← sum_mul]
    norm_num
  unfold ham
  apply (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => bound i j).trans
  simp only [sum_add_distrib,total]
  rw [sum_comm,total]

theorem one_sq {R : Finset (Fin n)} (xy : x ≠ y)
    (hs : s ∈ R) (hr : r ∈ R) (hx : x ∈ R) (hy : y ∈ R)
    (e : Y.val = sq s r x y X.val) : X = Y ∨ LocalStep R X Y := by
  let B := flip r x y X.val
  have h0 : X.val = flip r x y B := (inverse r x y X.val).symm
  have h1 : Y.val = flip s x y B := e
  have near : Inside R X Y := by
    intro i j hn
    by_cases h : B i j = X.val i j
    · rcases (at_flip xy h1).2 i j (h.trans_ne hn) with
        ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> exact ⟨by assumption,by assumption⟩
    · rcases (at_flip xy h0).2 i j h with
        ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> exact ⟨by assumption,by assumption⟩
  have h := fix_ham (at_flip xy h0)
  rw [ham_symm] at h
  have bd : ham X.val Y.val ≤ 8 :=
    (ham_tri _ B _).trans (Nat.add_le_add h (fix_ham (at_flip xy h1)))
  obtain ⟨p,k,first,last,le,step⟩ := connect near 1 bd
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact .inl (first.symm.trans last)
  have st := step 0 (by decide)
  change LocalStep R (p 0) (p 1) at st
  rw [first,last] at st
  exact .inr st
end Undir.Rev
