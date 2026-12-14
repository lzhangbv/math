import DirectedKTV.Record
import DirectedKTV.Partition
import DirectedKTV.Prefix

noncomputable section
namespace Q8.Coding
open Repair Incidence Orbit Partition Assemble Bridge
variable {n : ℕ} {r c : Margin n} {t : Index r c} {d : Arc n}
  {D L F : List (Arc n)} {w : Grid.Corner}

/-- Exactly an initial segment of the circuit minima is toggled.
The active circuit is included iff its own least cell has been toggled. -/
theorem exists_cut (h : Ordered t D) (eq : D = L ++ d :: F) (hw : Inside d.p d.q w) :
    ∃ cut : Fin (n^2+1), ∀ x : Cell n, H t.fst x.1 x.2 = true → Least t x →
      (d.grid (state t.fst.1.val L) w x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔
        (Mask.cellId n x).val < cut.val) := by
  classical
  have hd := h.plan.valid d (by simp [eq])
  have hu : d.used (d.u 0) (d.a 0) := .inl ⟨0,hd.hp,rfl,Or.inl rfl⟩
  obtain ⟨⟨y,_,hy⟩,_⟩ := key_spec (x:=(d.u 0,d.a 0)) hu
  have lt := (Mask.cellId n y).isLt
  let inc := d.chosen w y.1 y.2
  let k := if inc then key d + 1 else key d
  have hk : k < n^2 + 1 := by unfold k; split <;> omega
  refine ⟨⟨k,hk⟩,?_⟩
  intro x hx hm
  obtain ⟨hb,ha⟩ := h.threshold eq x hx hm
  have chosen : d.chosen w x.1 x.2 ↔ (Mask.cellId n x).val = key d ∧ inc := by
    have id (he : (Mask.cellId n x).val = key d) : x = y :=
      (Mask.cellId n).injective (Fin.ext (he.trans hy.symm))
    constructor
    · intro hg
      have he := ha.mp (Arc.chosen_used hw hg)
      exact ⟨he,by rw [id he] at hg; exact hg⟩
    · rintro ⟨he,hi⟩
      rw [id he]
      exact hi
  rw [h.plan.prefix_bits eq hw]
  have flip (b : Bool) (P : Prop) [Decidable P] : ((if P then !b else b) ≠ b ↔ P) := by
    by_cases hP : P <;> cases b <;> simp [hP]
  rw [flip,hb,chosen]
  change _ ↔ (Mask.cellId n x).val < k
  unfold k
  split <;> grind
end Q8.Coding
