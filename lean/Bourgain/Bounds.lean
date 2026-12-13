import Bourgain.Fourier

noncomputable section
open MeasureTheory Finset
open scoped ENNReal
namespace Bourgain

/-- A finite indexing of distinct frequencies on a common circle.
One can take all lattice points or a subset of the circle. -/
structure OnCircle {ι : Type} (n : ℕ) (v : ι → Freq) : Prop where
  positive : 1 ≤ n
  injective : Function.Injective v
  eq_radius : ∀ i, radius (v i) = n

def UniformAt (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ) (v : ι → Freq),
    OnCircle n v → ∀ a : ι → ℂ,
    lpNorm (series v a) (ENNReal.ofReal p) volume ≤ C * Real.sqrt (∑ i, ‖a i‖ ^ 2)

/-- Theorem A in Fourier form, with normalized Haar measure. -/
def TheoremA : Prop := ∀ p : ℝ, 1 ≤ p → UniformAt p

/-- The power on the constant is included so the bound is homogeneous in a. -/
def EnergyBound (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ) (v : ι → Freq),
    OnCircle n v → ∀ b : ι → ℝ, (∀ i, 0 ≤ b i) →
    energy k v b ≤ C ^ (2*k) * (∑ i, b i ^ 2) ^ k

theorem of_even_moment {p : ℝ} {k : ℕ} (hk : 0 < k) (hp : p ≤ ↑(2*k : ℕ))
    {ι : Type} [Fintype ι] (v : ι → Freq) (a : ι → ℂ) {D : ℝ} (hD : 0 ≤ D)
    (h : (∫ t : Torus, ‖series v a t‖ ^ (2*k)) ≤ D ^ (2*k)) :
    lpNorm (series v a) (ENNReal.ofReal p) volume ≤ D := by
  have hn : 2*k ≠ 0 := by omega
  have hp' : ENNReal.ofReal p ≤ ↑(2*k : ℕ) := by
    simpa using ENNReal.ofReal_le_ofReal hp
  calc
    _ ≤ lpNorm (series v a) ↑(2*k : ℕ) volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (ne_of_lt (series_memLp v a ↑(2*k : ℕ)).eLpNorm_lt_top)
        (eLpNorm_le_eLpNorm_of_exponent_le hp')
    _ ≤ D := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)
        (series_continuous v a).aestronglyMeasurable, ENNReal.toReal_natCast]
      simp_rw [Real.rpow_natCast]
      exact (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h
        (by positivity : 0 ≤ (↑(2*k : ℕ) : ℝ)⁻¹)).trans_eq (Real.pow_rpow_inv_natCast hD hn)

theorem EnergyBound.uniformAt {p : ℝ} {k : ℕ} (h : EnergyBound k) (hk : 0 < k)
    (hp : p ≤ ↑(2*k : ℕ)) : UniformAt p := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C, hC, fun ι _ n v hv a => of_even_moment hk hp v a (by positivity) ?_⟩
  refine (integral_even_le_energy v a k).trans ((h ι n v hv _ fun i => norm_nonneg (a i)).trans ?_)
  rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (by positivity)]

theorem theoremA_of_energies (h : ∀ k : ℕ, 2 ≤ k → EnergyBound k) : TheoremA := by
  intro p hp
  obtain ⟨k, hk⟩ := exists_nat_gt p
  apply (h (k+2) (by omega)).uniformAt (by omega)
  push_cast
  linarith

/-- It is sufficient to prove only the inductive step for k ≥ 3. -/
theorem theoremA_of_induction (base : EnergyBound 2)
    (step : ∀ k : ℕ, 3 ≤ k → (∀ j : ℕ, 2 ≤ j → j < k → EnergyBound j) → EnergyBound k) :
    TheoremA := by
  apply theoremA_of_energies
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rcases hk.eq_or_lt with he|hl
    · exact he ▸ base
    · exact step k hl fun j hj hjk => ih j hjk hj

end Bourgain
