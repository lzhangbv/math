import DirectedKTV.VWalsh
import DirectedKTV.SharpMix

/-! Recolouring of the paired difference under an arbitrary sign choice.
The two endpoint matrices remain feasible. The mate map at every vertex
is unchanged, and the map on the full weighted sample space is bijective. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Sharp Finset DirectedMix DirectedMix.Pairing
open scoped Classical
variable {n k : ℕ} {r c : Margin n}

structure Labelling (r c : Margin n) (k : ℕ) where
  key : Index r c → Cell n → Fin k
  same : ∀ t t', atCell t = atCell t' → key t = key t'
  stable : ∀ t x y, Reach t x y → key t x = key t y

namespace Labelling
variable (L : Labelling r c k) (p : Signs k) (t : Index r c)

def flag (i j : Fin n) := p (L.key t (i,j))
def left : Table n := fun i j => if L.flag p t i j then t.fst.2.val i j else t.fst.1.val i j
def right : Table n := fun i j => if L.flag p t i j then t.fst.1.val i j else t.fst.2.val i j

private theorem flag_eq (v : V n) (i : Fin n) :
    bit (L.flag p t) v (atCell t v i) = bit (L.flag p t) v i := by
  cases v with
  | inl a => exact congrArg p (L.stable t (a,i) _ (Reach.row _ _)).symm
  | inr a => exact congrArg p (L.stable t (i,a) _ (Reach.col _ _)).symm

private theorem mate_x (v : V n) (i : Fin n) :
    bit t.fst.1.val v (atCell t v i) = bit t.fst.2.val v i := by
  by_cases h : bit (H t.fst) v i = true
  · have hh := atCell_opp t v i h
    rw [support] at h
    revert h hh
    cases bit t.fst.1.val v i <;> cases bit t.fst.2.val v i <;>
      cases bit t.fst.1.val v (atCell t v i) <;> decide
  have e : atCell t v i = i := by simp [atCell,h]
  rw [e]
  rw [support] at h
  revert h;cases bit t.fst.1.val v i <;> cases bit t.fst.2.val v i <;> decide

def perm (v : V n) (i : Fin n) :=
  if bit (L.flag p t) v i then atCell t v i else i

theorem perm_inv (v : V n) : Function.Involutive (L.perm p t v) := by
  intro i
  unfold perm
  by_cases h : bit (L.flag p t) v i = true
  · simp only [h,ite_true,L.flag_eq]; exact atCell_inv _ _ _
  simp [h]

private theorem left_bit (v : V n) (i : Fin n) :
    bit (L.left p t) v i = bit t.fst.1.val v (L.perm p t v i) := by
  unfold perm
  split
  · rename_i h;rw [mate_x]
    cases v <;> simp only [bit,left] at * <;> rw [ite_eq_left h]
  rename_i h
  cases v <;> simp only [bit,left] at * <;> rw [ite_eq_right h]

private theorem right_bit (v : V n) (i : Fin n) :
    bit (L.right p t) v i = bit t.fst.2.val v (L.perm p t v i) := by
  have e := mate_x t v (atCell t v i)
  rw [atCell_inv] at e
  unfold perm
  split
  · rename_i h;rw [←e]
    cases v <;> simp only [bit,right] at * <;> rw [ite_eq_left h]
  rename_i h
  cases v <;> simp only [bit,right] at * <;> rw [ite_eq_right h]

theorem exact_of_bits {A : Table n} (hd : ∀ i, A i i = false) (B : State r c)
    (hb : ∀ v i, bit A v i = bit B.val v (L.perm p t v i)) : Exact r c A := by
  have eq (v : V n) : (∑ i, (bit A v i).toNat) = ∑ i, (bit B.val v i).toNat := by
    simp_rw [hb]
    exact (show Fin n ≃ Fin n from ⟨_,_,L.perm_inv p t v,L.perm_inv p t v⟩).sum_comp
      (fun i => (bit B.val v i).toNat)
  exact ⟨hd,fun i => (eq (.inl i)).trans (B.property.rows i),
    fun i => (eq (.inr i)).trans (B.property.cols i)⟩

def ends : Endpts r c :=
  (⟨L.left p t,L.exact_of_bits p t (fun i => by
      simp [left,t.fst.1.property.diag,t.fst.2.property.diag]) _ (L.left_bit p t)⟩,
   ⟨L.right p t,L.exact_of_bits p t (fun i => by
      simp [right,t.fst.1.property.diag,t.fst.2.property.diag]) _ (L.right_bit p t)⟩)

theorem sameH : H (L.ends p t) = H t.fst := by
  funext i j
  change xor (L.left p t i j) (L.right p t i j) = xor _ _
  unfold left right
  split
  · exact Bool.xor_comm _ _
  rfl

private theorem opp (v : V n) (i : Fin n) (hi : bit (H (L.ends p t)) v i = true) :
    bit (L.left p t) v (atCell t v i) ≠ bit (L.left p t) v i := by
  rw [L.sameH] at hi
  rw [left_bit,left_bit]
  unfold perm
  rw [flag_eq]
  split
  · rw [atCell_inv]; exact (atCell_opp t v i hi).symm
  exact atCell_opp t v i hi

private def paired (v : V n) (i : D (H (L.ends p t)) v) : D (H (L.ends p t)) v :=
  ⟨atCell t v i,by
    have aux (j) : bit (H (L.ends p t)) v j = true ↔ bit (H t.fst) v j = true := by rw [L.sameH]
    exact (aux _).mpr (atCell_mem _ _ _ ((aux _).mp i.property))⟩

private theorem paired_inv (v : V n) : Function.Involutive (L.paired p t v) :=
  fun i => Subtype.ext (atCell_inv t v i)

def repaint : Index r c := ⟨L.ends p t,fun v =>
  recode (colour _ v) (L.paired p t v) (L.paired_inv p t v) (fun i => L.opp p t v i i.property)⟩

theorem mates : atCell (L.repaint p t) = atCell t := by
  funext v i
  by_cases h : bit (H (L.ends p t)) v i = true
  · rw [atCell_eq (L.repaint p t) v ⟨i,h⟩]
    have e := mate_recode (colour (L.ends p t) v) (L.paired p t v) (L.paired_inv p t v)
      (fun j => L.opp p t v j j.property)
    exact congrArg Subtype.val (congrFun e ⟨i,h⟩)
  have h' : bit (H t.fst) v i ≠ true := by rwa [←L.sameH p t]
  change atCell (L.repaint p t) _ _ = _
  have h'' : bit (H (L.repaint p t).fst) v i ≠ true := h
  simp only [atCell,dite_eq_right h'',dite_eq_right h']

theorem new_flag (q : Signs k) : L.flag q (L.repaint p t) = L.flag q t := by
  unfold flag
  rw [L.same _ _ (L.mates p t)]

private theorem xor_ite (a b u v : Bool) :
    (if b then (if a then u else v) else (if a then v else u)) =
      (if xor a b then v else u) := by cases a <;> cases b <;> rfl

theorem twice (q : Signs k) :
    L.repaint q (L.repaint p t) = L.repaint (fun i => xor (p i) (q i)) t := by
  apply index_inj _ (by rw [mates,mates,mates])
  apply Prod.ext
  · apply Subtype.ext
    change L.left q (L.repaint p t) = L.left _ t
    funext i j
    change (if L.flag q (L.repaint p t) i j then L.right p t i j else L.left p t i j) = _
    rw [L.new_flag]
    unfold left right flag
    dsimp only
    exact xor_ite _ _ _ _
  · apply Subtype.ext
    change L.right q (L.repaint p t) = L.right _ t
    funext i j
    change (if L.flag q (L.repaint p t) i j then L.left p t i j else L.right p t i j) = _
    rw [L.new_flag]
    unfold left right flag
    dsimp only
    exact xor_ite _ _ _ _

theorem inv : Function.Involutive (L.repaint p) := by
  intro u
  rw [twice]
  simp only [Bool.xor_self]
  exact index_inj (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) (L.mates _ _)

theorem same_weight : wt (L.repaint p t) = wt t := by
  unfold wt den
  change 1 / (F (D (H (L.ends p t))):ℝ) = _
  rw [L.sameH]

theorem parity (f : State r c → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤
    ∑ t : Index r c, wt t * ∑ i : Fin k, diff f t.fst.1 (L.repaint (oneSign i) t).fst.1 := by
  have h := weighted_cube (k:=k) (wt (r:=r) (c:=c)) (fun _ => by unfold wt;positivity)
    L.repaint L.inv L.same_weight (fun t => f t.fst.1)
    (fun p t => by rw [twice]; simp; rfl)
    (fun p t i => by rw [twice]; congr 4; funext j; by_cases e : j=i <;> simp [Cube.toggle,oneSign,e])
  rw [← demand f]
  exact h

end Labelling
end Q8.Rev
