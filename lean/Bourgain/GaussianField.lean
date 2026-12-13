import Bourgain.AbsoluteHeight
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.IsIntegral
noncomputable section
open Finset NumberField IntermediateField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Gauss

/-- All specialised points and their ratios can be taken over one fixed
number field. Its discriminant does not depend on the circle. -/
abbrev QI := ↥(ℚ⟮Complex.I⟯)

instance qiNumberField : NumberField QI := by
  let : FiniteDimensional ℚ QI := adjoin.finiteDimensional (Complex.isIntegral_I ℚ)
  exact NumberField.mk

def inc : GaussianInt →+* QI :=
  GaussianInt.toComplex.codRestrict (ℚ⟮Complex.I⟯) fun x => by
    rw [GaussianInt.toComplex_def]
    exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) (mem_adjoin_simple_self _ _))

def alg : QI →+* Alg :=
  (ℚ⟮Complex.I⟯).val.toRingHom.codRestrict (algebraicClosure ℚ ℂ) fun x =>
    (adjoin_simple_le_iff.mpr (show Complex.I ∈ algebraicClosure ℚ ℂ from
      mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic)) x.property

@[simp] theorem alg_apply (x : QI) : (alg x : ℂ) = (x : ℂ) := rfl

def coord : Freq →+ QI := inc.toAddMonoidHom.comp emb

@[simp] theorem coord_complex (x : Freq) : (coord x : ℂ) = plane x := by
  change ((emb x : GaussianInt) : ℂ) = _
  rw [GaussianInt.toComplex_def]
  rfl

theorem coord_ne {n : ℕ} (hn : 0 < n) {x : Freq} (hx : radius x = n) : coord x ≠ 0 :=
  value_ne inc hn ⟨x,hx⟩

theorem height_coord {n : ℕ} (hn : 0 < n) {x y : Freq}
    (hx : radius x = n) (hy : radius y = n) :
    height (coord x / coord y) = circleDistance x y :=
  height_ratio inc hn ⟨x,hx⟩ ⟨y,hy⟩

theorem finite_height {F : Type} [Field F] [NumberField F] (M : ℝ) :
    {a : F | height a ≤ M}.Finite := by
  refine (Northcott.finite_le (h := Height.logHeight₁ (K := F))
    (M * Module.finrank ℚ F)).subset ?_
  intro a ha
  change height a ≤ _ at ha
  rw [height_eq] at ha
  exact (div_le_iff₀ (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)) :
    (0:ℝ) < Module.finrank ℚ F)).mp ha

end Bourgain.Gauss
