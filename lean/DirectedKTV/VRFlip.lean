import DirectedKTV.VRRepair
import DirectedKTV.VRSmall
noncomputable section
namespace Q8.Rev
open Repair Kernel LocalShort Finset Moves Sharp
open scoped Classical
variable {m : ℕ} {r c : Margin m} {A B : Table m} {x y i : Fin m}

def flipRow (s x y : Fin m) (A : Table m) : Table m :=
  fun i j => if i=s ∧ (j=x ∨ j=y) then !(A i j) else A i j
@[simp] theorem unflip (s x y : Fin m) (A : Table m) : flipRow s x y (flipRow s x y A) = A := by
  funext i j; unfold flipRow; split <;> simp

theorem move_equal (ne : x ≠ y) (g : GoodRow A x y i) : move A i x y = flipRow i x y A := by
  obtain ⟨_,hx,hy⟩ := g
  funext s t
  by_cases e : s=i
  · subst s
    by_cases et : t=x
    · simp [flipRow,move,et,hx]
    by_cases eu : t=y <;> simp [flipRow,move,et,eu,hy,ne.symm]
  simp [flipRow,move,e]

theorem flip_bound (s x y : Fin m) (A : Table m) : ham A (flipRow s x y A) ≤ 2 := by
  have h (i j : Fin m) : mismatch (A i j) (flipRow s x y A i j) ≤
      hit s i * (hit x j + hit y j) := by
    simp only [mismatch,flipRow,hit]
    split_ifs <;> simp_all
  unfold ham
  apply (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => h i j).trans
  simp only [←mul_sum,sum_add_distrib,sum_hit,←sum_mul]; norm_num

structure Pivot (A : Table m) (X : State r c) (i x y : Fin m) (d : Bool) : Prop where
  none : x=y → X.val=A
  spec : x≠y → X.val = flipRow i x y A ∧ A i x = d ∧ A i y = !d

variable {X : State r c} {d : Bool}
theorem Pivot.dist (h : Pivot A X i x y d) : ham A X.val ≤ 2 := by
  by_cases e : x=y
  · simp [h.none e]
  rw [(h.spec e).1]; exact flip_bound _ _ _ _

theorem Pivot.atCell (h : Pivot A X i x y d) (p q : Fin m) (ne : A p q ≠ X.val p q) :
    p=i ∧ (q=x ∨ q=y) := by
  by_cases e : x=y
  · exact (ne (by rw [h.none e])).elim
  by_contra he
  exact ne (by simp [(h.spec e).1,flipRow,he])

theorem horizontal (raw : Raw r c A x y) (ho : c y ≤ c x) :
    ∃ i, Pivot A (⟨_,(fixed raw ho).1⟩ : State r c) i x y true := by
  obtain ⟨i,h,_⟩ := (fixed raw ho).2.2.2
  refine ⟨i,(fixed raw ho).2.2.1,fun e => ?_⟩
  obtain ⟨g,f⟩ := h.resolve_left e
  exact ⟨f.trans (move_equal e g),g.2.1,g.2.2⟩

theorem vertical (raw : Raw r c A y x) (ho : c x ≤ c y) :
    ∃ i, Pivot A (⟨_,(fixed raw ho).1⟩ : State r c) i x y false := by
  obtain ⟨i,h,_⟩ := (fixed raw ho).2.2.2
  refine ⟨i,fun e => (fixed raw ho).2.2.1 e.symm,fun e => ?_⟩
  obtain ⟨g,f⟩ := h.resolve_left e.symm
  refine ⟨(f.trans (move_equal e.symm g)).trans ?_,g.2.2,g.2.1⟩
  funext p q; simp only [flipRow,or_comm (a:=q = y)]
end Q8.Rev
