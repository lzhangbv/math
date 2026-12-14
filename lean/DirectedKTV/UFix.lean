import DirectedKTV.USymDegree
import DirectedKTV.UndirReduce
import DirectedKTV.UTag
noncomputable section
namespace Undir.Project
open Q8 Q8.Assemble Q8.Grid Q8.Sharp BoxTags Finset
open Q8.Repair (Table Margin row col hit ham mismatch Compatible companion)
open scoped Classical
variable {n : ℕ} {d : Margin n} {X Y C Z A B : Table n} {a : Arc n}
  {x y l m : Fin n} {b : Box n} {e f : Edge}

theorem sym_ham (X A B : Table n) : ham (Sym X A) (Sym X B) ≤ 2 * ham A B := by
  have bd (i j : Fin n) : mismatch (Sym X A i j) (Sym X B i j) ≤
      mismatch (A i j) (B i j) + mismatch (A j i) (B j i) := by
    unfold mismatch
    by_cases h : A i j = B i j
    · by_cases g : A j i = B j i
      · simp [Sym,h,g]
      simp [g]; split <;> omega
    simp [h]; split <;> omega
  unfold ham
  rw [two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [← sum_add_distrib]
    exact sum_le_sum fun j _ => bd i j

def At (Z : Table n) (x y l : Fin n) (B : State d) : Prop :=
  (x=y → B.val = Z) ∧
  ∀ i j, Z i j ≠ B.val i j →
    (i = l ∧ (j=x ∨ j=y)) ∨ (j=l ∧ (i=x ∨ i=y))

theorem fix_ham {B : State d} (h : At Z x y l B) : ham Z B.val ≤ 4 := by
  let ind (i j : Fin n) := hit l i * (hit x j + hit y j)
  have bound (i j) : mismatch (Z i j) (B.val i j) ≤ ind i j + ind j i := by
    by_cases e : Z i j = B.val i j
    · simp [mismatch,e]
    rcases h.2 i j e with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      simp only [ind,hit,mismatch,ite_true,ite_eq_right e,one_mul] <;> omega
  have total : (∑ i, ∑ j, ind i j) = 2 := by
    simp only [ind,← mul_sum,sum_add_distrib,Repair.sum_hit,← sum_mul]
    norm_num
  unfold ham
  apply (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => bound i j).trans
  simp only [sum_add_distrib,total]
  rw [sum_comm,total]

theorem conf_trans (h : Confined b A B) (g : Confined b B C) : Confined b A C := by
  intro i j ne
  by_cases he : A i j = B i j
  · exact g i j (he ▸ ne)
  exact h i j he

theorem conf_sym (h : Confined b A B) : Confined b B A := fun i j e => h i j e.symm

theorem memRow (h : Has b.1 l) : l ∈ pool b :=
  mem_union.mpr (.inl (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩))
theorem memCol (h : Has b.2 x) : x ∈ pool b :=
  mem_union.mpr (.inr (mem_image.mpr ⟨h.choose,mem_univ _,h.choose_spec⟩))

theorem square (h : localTo b A B) : Confined b (Sym X A) (Sym X B) := by
  intro i j ne
  by_cases hg : A i j = B i j
  · have g : A j i ≠ B j i := by intro q; exact ne (by simp [Sym,hg,q])
    exact ⟨memCol (h _ _ g).2,memRow (h _ _ g).1⟩
  exact ⟨memRow (h _ _ hg).1,memCol (h _ _ hg).2⟩

theorem fix_conf {B : State d} (h : At Z x y l B) (hl : Has b.1 l)
    (hx : Has b.2 x) (hy : Has b.2 y) : Confined b Z B.val := by
  intro i j ne
  have a := memRow (b:=b) hl
  have u := memCol (b:=b) hx
  have v := memCol (b:=b) hy
  rcases h.2 i j ne with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> exact ⟨by assumption,by assumption⟩

theorem attach {t : Lift.Index d} {U V : State d}
    (h : TwoSided.Trail (fun X Y => Switch X Y ∧ Inside (pool b) X Y) 3 U V)
    (start : Confined b Z U.val)
    (record : ∀ P Q : State d, Switch P Q → Confined b Z P.val →
      Confined b P.val Q.val → Price.W t P Q) : TwoSided.Trail (Price.W t) 3 U V := by
  obtain ⟨p,k,h0,hk,le,path⟩ := h
  have prefix_ok (i : ℕ) (hi : i ≤ k) : Confined b Z (p i).val := by
    induction i with
    | zero => rw [h0]; exact start
    | succ i ih => exact conf_trans (ih (by omega)) (path i hi).2
  exact ⟨p,k,h0,hk,le,fun i hi =>
    record _ _ (path i hi).1 (prefix_ok i hi.le) (path i hi).2⟩
end Undir.Project
