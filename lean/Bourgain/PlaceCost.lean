import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import Mathlib.Tactic.Linarith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith
open Filter Function Finset
noncomputable section
open scoped Classical
namespace Bourgain.Adelic
variable {F : Type} [Field F] [NumberField F]

/-- The cost is a function of a rational prime, independent of the chosen
copy and of the number of places above that prime. -/
def fee (S : Finset ℕ) (b : Option Nat.Primes) :=
  ∑ p ∈ S, if b.map Subtype.val = some p then Real.log p else 0

theorem fee_nonneg (S : Finset ℕ) (b : Option Nat.Primes) : 0 ≤ fee S b := by
  apply sum_nonneg
  intro p _
  split
  · rcases Nat.eq_zero_or_pos p with h0|hp
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)
  · exact le_rfl

def primesOf (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) (p : ↥S) :
    Option Nat.Primes := some ⟨p.val,hs p p.property⟩

theorem fee_finite (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    Function.support (fee S) ⊆ ↑(univ.image (primesOf S hs)) := by
  intro b hb
  by_contra h
  apply hb
  apply sum_eq_zero
  intro p hp
  refine ite_eq_right (fun he => h (mem_image.mpr ⟨⟨p,hp⟩,mem_univ _,?_⟩))
  cases b with
  | none => cases he
  | some q =>
    have hv : q.val = p := Option.some.inj he
    unfold primesOf
    exact congrArg some (Subtype.ext hv.symm)

theorem fee_sum (F : Type) [Field F] [NumberField F] (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    HasSum (fun v : Place F => v.weight * fee S v.base) (∑ p ∈ S, Real.log p) := by
  have hf : HasFiniteSupport (fee S) := (finite_toSet _).subset (fee_finite S hs)
  have he : ∑ᶠ b, fee S b = ∑ p ∈ S, Real.log p := by
    have hin : Function.Injective (primesOf S hs) := by
      intro a b h
      unfold primesOf at h
      exact Subtype.ext (congrArg (fun p : Nat.Primes => p.val) (Option.some.inj h))
    rw [finsum_eq_sum_of_support_subset _ (fee_finite S hs),
      sum_image hin.injOn,
      sum_subtype S (fun _ => Iff.rfl)]
    refine sum_congr rfl fun p _ => ?_
    unfold fee
    rw [sum_eq_single_of_mem p.val p.property]
    · exact ite_eq_left rfl
    · intro q _ hq; exact ite_eq_right (fun h => hq (Option.some.inj h).symm)
  rw [← he,← Place.weighted_base F hf]
  exact hasSum_finsum ((Place.hasFiniteSupport_base hf).mul_right _)

theorem fee_bound {I : Type} (S : Finset ℕ) (v : Place F) (x : I → F)
    (h : ∀ p : Nat.Primes, v.base = some p → p.val ∉ S → ∀ j, v.abv (x j) = 1) :
    penalty v x ≤ fee S v.base := by
  unfold penalty
  split
  · exact fee_nonneg _ _
  · rename_i hn
    cases v with
    | inf _ => exact fee_nonneg _ _
    | fin v =>
      have hp : v.resPrime.val ∈ S := by_contra fun h' => hn (h v.resPrime rfl h')
      have he : fee S (Place.fin v).base = Real.log v.resPrime.val := by
        change (∑ p ∈ S, if some v.resPrime.val = some p then Real.log p else 0) = _
        rw [sum_eq_single_of_mem _ hp]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
      rw [he,step]
      exact div_le_self (Real.log_nonneg (by exact_mod_cast v.resPrime.property.one_le))
        (by exact_mod_cast v.e_pos)

def gain (v : Place F) (x : F) := Real.log (max (v.abv x) 1)

theorem gain_sum (x : F) :
    HasSum (fun v : Place F => v.weight * gain v x) (height x) := by
  let u : Fin 2 → F := ![x,1]
  have eq (v : Place F) : v.abvMax u = max (v.abv x) 1 := by
    refine le_antisymm (v.abvMax_le (by positivity) (fun i => ?_)) ?_
    · fin_cases i <;> simp [u]
    · exact max_le (v.le_abvMax (Set.finite_range u) 0)
        (by simpa [u] using v.le_abvMax (Set.finite_range u) 1)
  rw [height_eq,Height.logHeight₁_eq_logHeight,Place.logHeight_eq u (Set.finite_range u)]
  have hf := Place.hasFiniteSupport_log_abvMax (Set.finite_range u)
  have hs := hasSum_finsum (hf.mul_right Place.weight)
  simp only [Pi.mul_apply,eq] at hs
  change HasSum _ (∑ᶠ v : Place F, v.weight * Real.log (v.abvMax u))
  simp_rw [eq]; exact hs

def UnitOff (S : Finset ℕ) (a : F) :=
  ∀ (v : Place F) (p : Nat.Primes), v.base = some p → p.val ∉ S → v.abv a = 1

end Bourgain.Adelic
