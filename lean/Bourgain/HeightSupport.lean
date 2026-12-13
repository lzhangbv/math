import Bourgain.RatioSupport
import Mathlib.Data.Nat.Squarefree
noncomputable section
open Finset NumberField Filter
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
variable {F ι : Type} [Field F] [NumberField F]

theorem clear_height (x : F) :
    ∃ D : ℕ, 0 < D ∧ Real.log D ≤ height x * Module.finrank ℚ F ∧
      IsIntegral ℤ ((D : F)*x) := by
  obtain ⟨D,hD,hc,hi⟩ := Place.exists_denominator (fun _ : Unit => x) Set.finite_range_const
  refine ⟨D,hD,?_,hi ()⟩
  rw [height,affineHeight_eq Set.finite_range_const,div_mul_cancel₀ _
    (show (Module.finrank ℚ F : ℝ) ≠ 0 by exact_mod_cast Module.finrank_pos.ne')]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hc

theorem factors_weight {d : ℕ} (hd : 0 < d) : primeWeight d.primeFactors ≤ Real.log d := by
  have hh (p : ℕ) (hp : p ∈ d.primeFactors) : 0 < (p : ℝ) := by
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
  unfold primeWeight
  rw [← Real.log_prod (fun p hp => (hh p hp).ne')]
  exact Real.log_le_log (prod_pos hh) (by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hd d.prod_primeFactors_dvd))

theorem clear_le_one (v : FinPlace F) (x : F) {d : ℕ}
    (h : IsIntegral ℤ ((d : F)*x)) (hv : ¬ v.resPrime.val ∣ d) : v.abv x ≤ 1 := by
  have h₀ : (d : RingOfIntegers F) ∉ v.asIdeal := by rwa [v.natCast_mem]
  have h₁ : v.abv (d : F) = 1 := by simpa using (v.abv_eq_one_iff _).mpr h₀
  have h₂ : v.abv ((d : F)*x) ≤ 1 := (FinPlace.isIntegral_iff _).mp h v
  rwa [map_mul,h₁,one_mul] at h₂

theorem height_support {x : F} (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      primeWeight S ≤ (2 * Module.finrank ℚ F : ℝ) * height x ∧ UnitOff S x := by
  obtain ⟨D,hD,hc,hi⟩ := clear_height x
  obtain ⟨E,hE,he,hj⟩ := clear_height x⁻¹
  rw [height_inv] at he
  have hDE := Nat.mul_pos hD hE
  refine ⟨(D*E).primeFactors,fun _ hp => (Nat.mem_primeFactors.mp hp).1,
    (factors_weight hDE).trans ?_,?_⟩
  · rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    linarith
  intro v p hv hp
  cases v with
  | inf _ => cases hv
  | fin v =>
    change some v.resPrime = some p at hv
    cases Option.some.inj hv
    have h : ¬v.resPrime.val ∣ D*E := fun h =>
      hp (Nat.mem_primeFactors.mpr ⟨v.resPrime.property,h,hDE.ne'⟩)
    have h₁ := clear_le_one v x hi (fun hh => h (dvd_mul_of_dvd_left hh _))
    have h₂ := clear_le_one v x⁻¹ hj (fun hh => h (dvd_mul_of_dvd_right hh _))
    rw [map_inv₀,inv_le_one₀ (v.abv.pos hx)] at h₂
    exact le_antisymm h₁ h₂

theorem UnitOff.mono {S T : Finset ℕ} {x : F} (h : UnitOff S x) (hs : S ⊆ T) :
    UnitOff T x := fun v p hv hp => h v p hv (fun hm => hp (hs hm))

theorem family_support [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      primeWeight S ≤ (2 * Module.finrank ℚ F : ℝ) * ∑ i, height (x i) ∧
      ∀ i, UnitOff S (x i) := by
  choose T ht hh hu using fun i => height_support (hx i)
  refine ⟨univ.biUnion T,?_,?_,fun i => (hu i).mono (subset_biUnion_of_mem T (mem_univ i))⟩
  · intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact ht j p hj
  · rw [mul_sum]
    exact (weight_union univ T).trans (sum_le_sum fun i _ => hh i)

end Bourgain.Adelic
