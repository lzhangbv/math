import DirectedKTV.UndirSwitch
import DirectedKTV.TwoSided

/-!
# A symmetric difference descent for simple undirected switches

Choose two opposite differences at the same pivot. Column-sum balance,
after cancelling the two possible occurrences of the edge between its
neighbours, finds a second pivot at which one side can switch.
-/
noncomputable section
namespace Undir
open Q8.Repair Q8.Kernel Q8.Proposal Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : State d} {s : Finset (Fin n)}

def Inside (s : Finset (Fin n)) (A B : State d) :=
  ∀ i j, A.val i j ≠ B.val i j → i ∈ s ∧ j ∈ s

theorem Inside.symm (h : Inside s A B) : Inside s B A := fun i j ne => h i j ne.symm

theorem Inside.trans {C : State d} (h : Inside s A B) (g : Inside s B C) : Inside s A C := by
  intro i j ne
  by_cases e : A.val i j = B.val i j
  · exact g i j (fun h' => ne (e.trans h'))
  exact h i j e

private theorem imbalance {f g : Fin n → Bool}
    (he : (∑ j,(f j).toNat) = ∑ j,(g j).toNat)
    {i : Fin n} (hi : f i = true) (hj : g i = false) :
    ∃ j, f j = false ∧ g j = true := by
  by_contra! hn
  have hle (j) (_ : j ∈ univ) : (g j).toNat ≤ (f j).toNat := by
    cases h : f j
    · simp [Bool.eq_false_of_not_eq_true (hn j h)]
    · cases g j <;> decide
  have lt : (∑ j,(g j).toNat) < ∑ j,(f j).toNat :=
    sum_lt_sum hle ⟨i,mem_univ _,by simp [hi,hj]⟩
  exact lt.ne he.symm

private theorem pivot (hne : A ≠ B) :
    ∃ i a b, A.val i a = true ∧ A.val i b = false ∧
      B.val i a = false ∧ B.val i b = true := by
  have h : ∃ i j, A.val i j ≠ B.val i j := by
    by_contra! hn
    exact hne (Subtype.ext (funext fun i => funext fun j => hn i j))
  obtain ⟨i,j,hij⟩ := h
  have he : (∑ k,(A.val i k).toNat) = ∑ k,(B.val i k).toNat := by
    have row_eq (X : State d) : (∑ k,(X.val i k).toNat) = d i := by
      refine Eq.trans ?_ (X.property.cols i)
      exact sum_congr rfl (fun k _ => congrArg Bool.toNat (X.property.sym i k))
    rw [row_eq,row_eq]
  cases ha : A.val i j
  · have hb := Bool.eq_true_of_not_eq_false (fun hh => hij (ha.trans hh.symm))
    obtain ⟨k,bb,aa⟩ := imbalance he.symm hb ha
    exact ⟨i,k,j,aa,ha,bb,hb⟩
  · have hb := Bool.eq_false_of_not_eq_true (fun hh => hij (ha.trans hh.symm))
    obtain ⟨k,aa,bb⟩ := imbalance he ha hb
    exact ⟨i,j,k,ha,aa,hb,bb⟩

private theorem pivot₂ {i a b : Fin n}
    (ha : A.val i a = true) (hb : A.val i b = false)
    (ga : B.val i a = false) (gb : B.val i b = true) :
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧
      (A.val j a ≠ B.val j a ∨ A.val j b ≠ B.val j b) ∧
      ((A.val j b = true ∧ A.val j a = false) ∨
       (B.val j a = true ∧ B.val j b = false)) := by
  have ia : i ≠ a := by rintro rfl; simp [A.property.diag] at ha
  have ib : i ≠ b := by rintro rfl; simp [B.property.diag] at gb
  have ab : a ≠ b := by rintro rfl; simp [ha] at hb
  let f (j : Fin n) := (A.val j a).toNat + (B.val j b).toNat
  let g (j : Fin n) := (A.val j b).toNat + (B.val j a).toNat
  let S := ((univ : Finset (Fin n)).erase a).erase b
  have he : ∑ j ∈ S, f j = ∑ j ∈ S, g j := by
    have hall : ∑ j, f j = ∑ j, g j := by
      simp only [f,g,sum_add_distrib]
      change col A.val a + col B.val b = col A.val b + col B.val a
      rw [A.property.cols,A.property.cols,B.property.cols,B.property.cols,add_comm]
    have pair : f a + f b = g a + g b := by
      simp [f,g,A.property.diag,B.property.diag,A.property.sym b a,B.property.sym b a,add_comm]
    have split' (v : Fin n → ℕ) : ∑ j,v j = v a + v b + ∑ j ∈ S,v j := by
      have ba : b ∈ (univ : Finset (Fin n)).erase a := by simp [ab.symm]
      rw [← add_sum_erase _ v (mem_univ a),← add_sum_erase _ v ba,← add_assoc]
    rw [split' f,split' g,pair] at hall
    exact Nat.add_left_cancel hall
  have hi : i ∈ S := by simp [S,ia,ib]
  have strict : g i < f i := by simp [f,g,ha,hb,ga,gb]
  have witness : ∃ j ∈ S, f j < g j := by
    by_contra! hn
    exact (sum_lt_sum hn ⟨i,hi,strict⟩).ne he.symm
  obtain ⟨j,hj,hlt⟩ := witness
  have ji : j ≠ i := by rintro rfl; omega
  simp only [S,mem_erase,mem_univ,and_true] at hj
  refine ⟨j,ji,hj.2,hj.1,?_⟩
  unfold f g at hlt
  revert hlt
  cases A.val j a <;> cases A.val j b <;> cases B.val j a <;> cases B.val j b <;> decide

private def pt (x y i j : Fin n) := if i = x then hit y j else 0
private def edge (x y i j : Fin n) := pt x y i j + pt y x i j

private theorem edge_count (x y : Fin n) : (∑ i,∑ j,edge x y i j) = 2 := by
  simp only [edge,pt,sum_add_distrib,sum_ite_irrel,sum_hit,sum_const_zero]
  rw [sum_at,sum_at]

private theorem edge_off {x y i j : Fin n}
    (h : ¬ (i = x ∧ j = y ∨ i = y ∧ j = x)) : edge x y i j = 0 := by
  unfold edge pt hit; grind

private theorem decrease {C : State d} {p : Quad n} {u v : Fin n}
    (c : toggle p A.val = C.val)
    (huv : (u = p 2 ∧ v = p 3) ∨ (u = p 3 ∧ v = p 2))
    (da : A.val (p 0) (p 2) ≠ B.val (p 0) (p 2))
    (db : A.val (p 0) (p 3) ≠ B.val (p 0) (p 3))
    (du : A.val (p 1) u ≠ B.val (p 1) u) :
    6 ≤ ham A.val B.val ∧ ham C.val B.val + 4 ≤ ham A.val B.val := by
  let f (i j : Fin n) := edge (p 0) (p 2) i j + edge (p 0) (p 3) i j + edge (p 1) u i j
  let g (i j : Fin n) := edge (p 1) v i j
  have e01 := p.injective.ne (show (0:Fin 4) ≠ 1 by decide)
  have e02 := p.injective.ne (show (0:Fin 4) ≠ 2 by decide)
  have e03 := p.injective.ne (show (0:Fin 4) ≠ 3 by decide)
  have e12 := p.injective.ne (show (1:Fin 4) ≠ 2 by decide)
  have e13 := p.injective.ne (show (1:Fin 4) ≠ 3 by decide)
  have e23 := p.injective.ne (show (2:Fin 4) ≠ 3 by decide)
  have e0u : p 0 ≠ u := by grind
  have e1u : p 1 ≠ u := by grind
  have e0v : p 0 ≠ v := by grind
  have e1v : p 1 ≠ v := by grind
  have euv : u ≠ v := by grind
  have sym (i j) : f i j = f j i := by
    have a (x y) : edge x y i j = edge x y j i := by unfold edge pt hit; grind
    simp only [f,a]
  have b (i j : Fin n) : f i j ≤ mismatch (A.val i j) (B.val i j) ∧
      mismatch (C.val i j) (B.val i j) + f i j ≤ mismatch (A.val i j) (B.val i j) + g i j := by
    have h (x y : Fin n) (hd : A.val x y ≠ B.val x y) (hxy : Across p x y)
        (hf : f x y = 1) :
        f x y ≤ mismatch (A.val x y) (B.val x y) ∧
        mismatch (C.val x y) (B.val x y) + f x y ≤ mismatch (A.val x y) (B.val x y) + g x y := by
      rw [hf,← c, toggle,ite_eq_left hxy]
      revert hd
      cases A.val x y <;> cases B.val x y <;> simp [mismatch]
    have f02 : f (p 0) (p 2) = 1 := by simp [f,edge,pt,hit,e01,e02,e03,e23]
    have f03 : f (p 0) (p 3) = 1 := by simp [f,edge,pt,hit,e01,e02,e03,e23.symm]
    have f1u : f (p 1) u = 1 := by simp [f,edge,pt,hit,e01.symm,e12,e13,e1u]
    by_cases hxy : Across p i j
    · have ch : (i = p 0 ∧ j = p 2) ∨ (i = p 0 ∧ j = p 3) ∨
          (j = p 0 ∧ i = p 2) ∨ (j = p 0 ∧ i = p 3) ∨
          (i = p 1 ∧ j = u) ∨ (j = p 1 ∧ i = u) ∨
          (i = p 1 ∧ j = v) ∨ (j = p 1 ∧ i = v) := by unfold Across at hxy; grind
      rcases ch with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h _ _ da hxy f02
      · exact h _ _ db hxy f03
      · exact h _ _ (by rw [A.property.sym,B.property.sym]; exact da) hxy ((sym _ _).trans f02)
      · exact h _ _ (by rw [A.property.sym,B.property.sym]; exact db) hxy ((sym _ _).trans f03)
      · exact h _ _ du hxy f1u
      · exact h _ _ (by rw [A.property.sym,B.property.sym]; exact du) hxy ((sym _ _).trans f1u)
      · have hf : f (p 1) j = 0 := by simp [f,edge,pt,hit,e01.symm,e12,e13,e1u,euv.symm]
        have hg : g (p 1) j = 1 := by simp [g,edge,pt,hit,e1v]
        rw [hf,hg]; unfold mismatch; split <;> split <;> omega
      · have hf : f i (p 1) = 0 := by
          rw [sym]; simp [f,edge,pt,hit,e01.symm,e12,e13,e1u,euv.symm]
        have hg : g i (p 1) = 1 := by simp [g,edge,pt,hit,e1v.symm]
        rw [hf,hg]; unfold mismatch; split <;> split <;> omega
    have hf : f i j = 0 := by
      unfold f; unfold Across at hxy
      rw [edge_off (by grind),edge_off (by grind),edge_off (by grind)]
    rw [← c,toggle,ite_eq_right hxy,hf]
    simp
  have hf : ∑ i,∑ j,f i j = 6 := by simp only [f,sum_add_distrib,edge_count]
  have hg : ∑ i,∑ j,g i j = 2 := edge_count _ _
  refine ⟨?_,?_⟩
  · rw [← hf]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => (b i j).1
  have he := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => (b i j).2))
  simp only [sum_add_distrib,hf,hg] at he
  unfold ham
  omega

def LocalStep (s : Finset (Fin n)) (X Y : State d) := Switch X Y ∧ Inside s X Y

theorem LocalStep.symm (h : LocalStep s A B) : LocalStep s B A := ⟨h.1.symm,h.2.symm⟩

private theorem progress {p : Quad n} (h : Inside s A B) (r : readyQ A.val p)
    (da : A.val (p 0) (p 2) ≠ B.val (p 0) (p 2))
    (db : A.val (p 0) (p 3) ≠ B.val (p 0) (p 3))
    (dj : A.val (p 1) (p 2) ≠ B.val (p 1) (p 2) ∨ A.val (p 1) (p 3) ≠ B.val (p 1) (p 3)) :
    ∃ C : State d, LocalStep s A C ∧ 6 ≤ ham A.val B.val ∧
      ham C.val B.val + 4 ≤ ham A.val B.val := by
  let C : State d := ⟨toggle p A.val,exact_toggle r⟩
  refine ⟨C,⟨⟨p,r,rfl⟩,?_⟩,?_⟩
  · obtain ⟨p0,p2⟩ := h _ _ da
    have p3 := (h _ _ db).2
    have p1 : p 1 ∈ s := dj.elim (fun e => (h _ _ e).1) (fun e => (h _ _ e).1)
    intro i j e
    have g : Across p i j := by
      by_contra hn
      exact e (by simp [C,toggle,hn])
    unfold Across at g; grind
  rcases dj with a|b
  · exact decrease (C:=C) (p:=p) rfl (.inl ⟨rfl,rfl⟩) da db a
  exact decrease (C:=C) (p:=p) rfl (.inr ⟨rfl,rfl⟩) da db b

theorem reduce (h : Inside s A B) (hne : A ≠ B) :
    6 ≤ ham A.val B.val ∧ ∃ C : State d,
      (LocalStep s A C ∧ ham C.val B.val + 4 ≤ ham A.val B.val) ∨
      (LocalStep s C B ∧ ham A.val C.val + 4 ≤ ham A.val B.val) := by
  obtain ⟨i,a,b,ha,hb,ga,gb⟩ := pivot hne
  have ia : i ≠ a := by rintro rfl; simp [A.property.diag] at ha
  have ib : i ≠ b := by rintro rfl; simp [B.property.diag] at gb
  have ab : a ≠ b := by rintro rfl; simp [ha] at hb
  have da : A.val i a ≠ B.val i a := by simp [ha,ga]
  have db : A.val i b ≠ B.val i b := by simp [hb,gb]
  obtain ⟨j,ji,ja,jb,dj,good|good⟩ := pivot₂ ha hb ga gb
  · let p := quad i j a b ji.symm ia ib ja jb ab
    obtain ⟨C,hh,m,k⟩ := progress (p:=p) h ⟨ha,hb,good⟩ da db dj
    exact ⟨m,C,.inl ⟨hh,k⟩⟩
  let p := quad i j b a ji.symm ib ia jb ja ab.symm
  obtain ⟨C,hh,m,k⟩ := progress (p:=p) h.symm ⟨gb,ga,good⟩ db.symm da.symm
    (dj.elim (fun g => .inr g.symm) (fun g => .inl g.symm))
  rw [ham_symm B.val] at m k
  rw [ham_symm C.val] at k
  exact ⟨m,C,.inr ⟨hh.symm,k⟩⟩

theorem connect (h : Inside s A B) (k : ℕ) (hd : ham A.val B.val ≤ 4*k + 4) :
    TwoSided.Trail (LocalStep s) k A B := by
  induction k generalizing A B with
  | zero =>
    by_cases he : A = B
    · subst B; exact .nil _ _
    have h6 := (reduce h he).1
    omega
  | succ k ih =>
    by_cases he : A = B
    · subst B; exact .nil _ _
    obtain ⟨_,C,⟨g,dg⟩|⟨g,dg⟩⟩ := reduce h he
    · have adj : TwoSided.Trail (LocalStep s) 1 A C := .single (.inr g)
      exact (adj.trans (ih (g.2.symm.trans h) (by omega))).mono (by omega)
    exact (ih (h.trans g.2.symm) (by omega)).trans (.single (.inr g))

theorem short_connector (h : Inside s A B) (hd : ham A.val B.val ≤ 16) :
    TwoSided.Trail (fun X Y => Switch X Y ∧ Inside s X Y) 3 A B := connect h 3 hd

end Undir
