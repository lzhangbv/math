import DirectedKTV.URecord
import DirectedKTV.UBudget
import DirectedKTV.UndirNear
import DirectedKTV.RepairFlow

/-! The public witness attached to a step of the undirected walk. -/
noncomputable section
namespace Undir.Price
open Q8.Repair Undir.BoxTags
open scoped Classical
variable {n : ℕ} {d : Margin n}

def Tag (x y : State d) (b : Q8.Sharp.Box n) (t : Lift.Index d) :=
  Confined b x.val y.val ∧ ∃ (R L : Table n) (red : Bool),
    Record.Valid t b R L red ∧ Confined b R x.val ∧
    Raw d L (b.2 2) (b.2 0) ∧ d (b.2 0) ≤ d (b.2 2)

def W (t : Lift.Index d) (x y : State d) := Switch x y ∧ ∃ b, Tag x y b t
end Undir.Price
