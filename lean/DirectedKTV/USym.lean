import DirectedKTV.UndirBase
import DirectedKTV.PanePath
namespace Undir
open Q8.Repair
variable {n : ℕ}
def Sym (X Z : Table n) : Table n :=
  fun i j => if X i j = Z i j then Z j i else Z i j
theorem sym_apply {X Z : Table n} (h : Graph X) (i j : Fin n) :
    Sym X Z i j = Sym X Z j i := by
  unfold Sym
  rw [h.sym i j]
  cases X j i <;> cases Z i j <;> cases Z j i <;> decide
theorem sym_ne {X Z : Table n} (h : Graph X) (i j : Fin n) :
    Sym X Z i j ≠ X i j ↔ Z i j ≠ X i j ∨ Z j i ≠ X j i := by
  unfold Sym
  rw [h.sym i j]
  cases X j i <;> cases Z i j <;> cases Z j i <;> decide
end Undir
