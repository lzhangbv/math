import DirectedKTV.Kernel
import DirectedKTV.Encoding

/- The route index is the actual space of ordered endpoint pairs, each with
   its own fibre of all red-blue bijections on the symmetric difference. -/
noncomputable section
namespace Q8.Incidence
open Q8.Repair Q8.Kernel DirectedMix DirectedMix.Pairing Finset
variable {n : ℕ} {r c : Margin n}

abbrev V (n : ℕ) := Fin n ⊕ Fin n
abbrev Endpts (r c : Margin n) := State r c × State r c
def bit (X : Table n) : V n → Fin n → Bool
  | .inl i, j => X i j
  | .inr j, i => X i j

def delta (X Y : Table n) : Table n := fun i j => xor (X i j) (Y i j)

theorem delta_comp (X Y Z : Table n) :
    delta Z (companion X Y Z) = delta X Y := by
  funext i j
  unfold delta companion
  cases X i j <;> cases Y i j <;> cases Z i j <;> decide

theorem delta_right {X Y Y' : Table n} (h : delta X Y = delta X Y') : Y = Y' := by
  funext i j
  have e := congrFun (congrFun h i) j
  unfold delta at e
  revert e
  cases X i j <;> cases Y i j <;> cases Y' i j <;> decide

def H (z : Endpts r c) := delta z.1.val z.2.val

abbrev D (A : Table n) (v : V n) := {i : Fin n // bit A v i = true}
abbrev colour (z : Endpts r c) (v : V n) (i : D (H z) v) := bit z.1.val v i
abbrev Psi (z : Endpts r c) := Systems (D (H z)) (colour z)
abbrev Index (r c : Margin n) := Sigma (fun z : Endpts r c => Psi z)
def den (t : Index r c) := F (D (H t.fst))

theorem balance (z : Endpts r c) (v : V n) :
    ∑ i, (bit z.1.val v i).toNat = ∑ i, (bit z.2.val v i).toNat := by
  cases v with
  | inl i => exact (z.1.property.rows i).trans (z.2.property.rows i).symm
  | inr j => exact (z.1.property.cols j).trans (z.2.property.cols j).symm

theorem support (z : Endpts r c) (v : V n) (i : Fin n) :
    bit (H z) v i = xor (bit z.1.val v i) (bit z.2.val v i) := by cases v <;> rfl

theorem local_balance (z : Endpts r c) (v : V n) :
    Fintype.card (Red (colour z v)) = Fintype.card (Blue (colour z v)) := by
  let T := fun i => bit (H z) v i = true
  let x := bit z.1.val v
  let y := bit z.2.val v
  have eq : ∑ i : D (H z) v, (x i).toNat = ∑ i : D (H z) v, (y i).toNat := by
    have h : ∑ i, (x i).toNat = ∑ i, (y i).toNat := balance z v
    rw [← Fintype.sum_subtype_add_sum_subtype T (fun i => (x i).toNat),
        ← Fintype.sum_subtype_add_sum_subtype T (fun i => (y i).toNat)] at h
    have he : ∑ i : {i // ¬ T i}, (x i).toNat = ∑ i : {i // ¬ T i}, (y i).toNat := by
      apply sum_congr rfl
      intro i _
      have hn : xor (x i) (y i) ≠ true := fun h' => i.property ((support z v i).trans h')
      revert hn
      cases x i <;> cases y i <;> decide
    rw [he] at h
    exact Nat.add_right_cancel h
  have complement (i : D (H z) v) : y i = !(x i) := by
    have h : xor (x i) (y i) = true := (support z v i).symm.trans i.property
    revert h
    cases x i <;> cases y i <;> decide
  have count (P : D (H z) v → Prop) [DecidablePred P] :
      Fintype.card {i // P i} = ∑ i, if P i then 1 else 0 := by
    rw [Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [count,count]
  convert eq using 1
  · exact sum_congr rfl fun i _ => by change (if x i = true then 1 else 0) = (x i).toNat; cases x i <;> rfl
  · exact sum_congr rfl fun i _ => by
      change (if ¬x i = true then 1 else 0) = (y i).toNat
      rw [complement]
      cases x i <;> rfl

def somePsi (z : Endpts r c) : Psi z :=
  fun v => Fintype.equivOfCardEq (local_balance z v)

theorem multiplicity (z : Endpts r c) :
    (univ.filter fun t : Index r c => t.fst = z).card = F (D (H z)) := by
  rw [fibre_card]
  exact systems_card _ _ (somePsi z)

def atCell (t : Index r c) (v : V n) (i : Fin n) : Fin n :=
  if h : bit (H t.fst) v i = true then (mate (t.snd v) ⟨i,h⟩).val else i

theorem atCell_eq (t : Index r c) (v : V n) (i : D (H t.fst) v) :
    atCell t v i = (mate (t.snd v) i).val := by
  simp only [atCell,dite_eq_left i.property]

theorem index_inj {t s : Index r c} (he : t.fst = s.fst)
    (hp : atCell t = atCell s) : t = s := by
  rcases t with ⟨z,ψ⟩
  rcases s with ⟨w,φ⟩
  change z = w at he
  subst w
  suffices ψ = φ by rw [this]
  funext v
  apply mate_inj
  funext i
  apply Subtype.ext
  exact ((atCell_eq ⟨z,ψ⟩ v i).symm.trans
    (congrFun (congrFun hp v) i)).trans (atCell_eq ⟨z,φ⟩ v i)

end Q8.Incidence

namespace Q8.Incidence
open Q8.Repair Q8.Kernel DirectedMix DirectedMix.Pairing
variable {n : ℕ} {r c : Margin n}

theorem atCell_inv (t : Index r c) (v : V n) : Function.Involutive (atCell t v) := by
  intro i
  by_cases hi : bit (H t.fst) v i = true
  · let u : D (H t.fst) v := ⟨i,hi⟩
    rw [atCell_eq t v u, atCell_eq t v (mate (t.snd v) u),mate_inv]
  · simp only [atCell,dite_eq_right hi]

theorem atCell_mem (t : Index r c) (v : V n) (i : Fin n) (hi : bit (H t.fst) v i = true) :
    bit (H t.fst) v (atCell t v i) = true := by
  rw [atCell_eq t v ⟨i,hi⟩]
  exact (mate (t.snd v) ⟨i,hi⟩).property

theorem atCell_opp (t : Index r c) (v : V n) (i : Fin n) (hi : bit (H t.fst) v i = true) :
    bit t.fst.1.val v (atCell t v i) ≠ bit t.fst.1.val v i := by
  rw [atCell_eq t v ⟨i,hi⟩]
  exact mate_opp (t.snd v) ⟨i,hi⟩
end Q8.Incidence
