import Bourgain.Main
import Bourgain.ArithmeticCover

noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate ENNReal
namespace Bourgain

/-- The uniform estimate for every finite exponent and injectively
indexed subset of a positive lattice circle. -/
theorem theoremA : TheoremA := theoremA_of_theoremB theoremB

/-- Theorem A in the full-circle normalization of the paper. -/
theorem bourgain (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℂ,
      lpNorm (series point a) (ENNReal.ofReal p) volume ≤
        C * Real.sqrt (∑ x, ‖a x‖ ^ 2) :=
  theoremA.full_circle p hp

end Bourgain
