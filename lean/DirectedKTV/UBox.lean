import DirectedKTV.Pane

/-! The eight labels of one square, pooled as actual graph vertices. -/
noncomputable section
namespace Undir.BoxTags
open Q8.Repair Finset
variable {n : ℕ}

def pool (b : Q8.Sharp.Box n) : Finset (Fin n) := univ.image b.1 ∪ univ.image b.2

theorem pool_card (b : Q8.Sharp.Box n) : (pool b).card ≤ 8 := by
  apply (card_union_le _ _).trans
  refine (Nat.add_le_add card_image_le card_image_le).trans ?_
  simp

def Confined (b : Q8.Sharp.Box n) (R U : Table n) :=
  ∀ i j, R i j ≠ U i j → i ∈ pool b ∧ j ∈ pool b

end Undir.BoxTags
