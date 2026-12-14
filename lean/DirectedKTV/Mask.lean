import DirectedKTV.Repair
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A padded list of differing binary cells

Cell labels occupy the first n² symbols. The last symbol is reserved for padding.
Any fixed enumeration of each finite set works.
-/
noncomputable section
namespace Q8.Mask
open Q8.Repair Finset

abbrev Cell (n : ℕ) := Fin n × Fin n
variable {n a : ℕ}

def cellId (n : ℕ) : Cell n ≃ Fin (n^2) :=
  Fintype.equivFinOfCardEq (by simp [Cell, sq])

def pad (a : ℕ) (s : Finset (Cell n)) (k : Fin a) : Fin (n^2 + 1) :=
  if hk : k.val < s.card then
    (cellId n (s.equivFin.symm ⟨k.val, hk⟩).val).castSucc
  else Fin.last (n^2)

theorem pad_mem {s : Finset (Cell n)} (hs : s.card ≤ a) (u : Cell n) :
    u ∈ s ↔ ∃ k, pad a s k = (cellId n u).castSucc := by
  constructor
  · intro hu
    let v : s := ⟨u,hu⟩
    let t := s.equivFin v
    refine ⟨⟨t.val,t.isLt.trans_le hs⟩,?_⟩
    unfold pad
    simp only [t.isLt, ↓reduceDIte]
    change (cellId n (s.equivFin.symm (s.equivFin v)).val).castSucc = _
    rw [Equiv.symm_apply_apply]
  · rintro ⟨k,hk⟩
    unfold pad at hk
    split at hk
    · have h := (cellId n).injective (Fin.castSucc_injective _ hk)
      rw [← h]
      exact Subtype.property _
    · exact (Fin.castSucc_ne_last _ hk.symm).elim

theorem pad_injective {s t : Finset (Cell n)}
    (he : pad a s = pad a t) (hs : s.card ≤ a) (ht : t.card ≤ a) : s = t := by
  ext u
  rw [pad_mem hs, pad_mem ht, he]

def support (A B : Table n) : Finset (Cell n) :=
  univ.filter fun u => A u.1 u.2 ≠ B u.1 u.2

theorem support_card (A B : Table n) : (support A B).card = ham A B := by
  rw [support, card_filter, Fintype.sum_prod_type]
  simp [ham, mismatch]

theorem support_injective {A B C : Table n} (hs : support A B = support A C) : B = C := by
  funext i j
  have h : (i,j) ∈ support A B ↔ (i,j) ∈ support A C := by rw [hs]
  simp only [support, mem_filter, mem_univ, true_and] at h
  cases ha : A i j <;> cases hb : B i j <;> cases hc : C i j <;> simp_all

def enc (a : ℕ) (A B : Table n) : Fin a → Fin (n^2 + 1) :=
  pad a (support A B)

theorem decode {A B C : Table n} (he : enc a A B = enc a A C)
    (hb : ham A B ≤ a) (hc : ham A C ≤ a) : B = C := by
  apply support_injective (A:=A)
  exact pad_injective he ((support_card A B).trans_le hb) ((support_card A C).trans_le hc)

end Q8.Mask
