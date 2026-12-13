import Bourgain.NormForm
import Bourgain.Spectrum

/-! Passage from the uniform Fourier estimate to the Laplace equation. -/
open MeasureTheory UnitAddTorus
open scoped ENNReal Bourgain
noncomputable section
namespace Independent

/-- Convert the coefficient norm to the function norm at the same exponent p. -/
theorem norm_from_A (h : Bourgain.TheoremA) : NormEstimate := by
  intro p hp
  obtain ⟨C,hC,H⟩ := h p hp
  refine ⟨C,hC,fun ι _ n hn v hv hr a => ?_⟩
  change lpNorm (Bourgain.series v a) (ENNReal.ofReal p) volume ≤
    C * lpNorm (Bourgain.series v a) 2 volume
  rw [Bourgain.series_parseval hv]
  exact H ι n v ⟨hn,hv,hr⟩ a

/-- The classical eigenfunction estimate with no Fourier-support assumption. -/
theorem checked_eigen : EigenEstimate := to_eigen (norm_from_A Bourgain.theoremA)

end Independent

namespace Bourgain

/-- Bourgain's estimate for all classical eigenfunctions of the standard
two-torus, including constant functions. The constant depends only on p. -/
theorem bourgain_eigenfunctions (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ℝ) (f : C(UnitAddTorus (Fin 2), ℂ)),
      Independent.Eigen f E →
        lpNorm f (ENNReal.ofReal p) volume ≤ C * lpNorm f 2 volume :=
  Independent.checked_eigen p hp

end Bourgain
