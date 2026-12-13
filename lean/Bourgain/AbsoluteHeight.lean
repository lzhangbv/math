import Bourgain.Primitive
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import Mathlib.Algebra.Ring.Int.Parity
noncomputable section
open Finset NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Gauss
open Adelic
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (φ : GaussianInt →+* F)

theorem max_one (a b : ℝ) (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a*b = 1) :
    max a 1 * max b 1 = max a b := by
  by_cases hu : a ≤ 1
  · have hv : 1 ≤ b := h.ge.trans (mul_le_of_le_one_left hb hu)
    rw [max_eq_right hu,max_eq_left hv,one_mul,max_eq_right (hu.trans hv)]
  · have hv : b ≤ 1 := (le_mul_of_one_le_left hb (not_le.mp hu).le).trans_eq h
    rw [max_eq_right hv,max_eq_left (not_le.mp hu).le,mul_one,max_eq_left (hv.trans (not_le.mp hu).le)]

theorem local_primitive (hn : 0 < n) (x y : Circle n) (v : FinPlace F) :
    v.abv (denominator (point x) (point y) : F) *
      max (v.abv (ratio φ x y)) (v.abv (ratio φ y x)) = 1 := by
  let D := denominator (point x) (point y)
  have hD : 0 < D := denominator_pos hn y.property _
  have he := denominator_symm (show radius (point y) = n from y.property)
    (show radius (point x) = n from x.property)
  have h1 := (FinPlace.isIntegral_iff _).mp (clear_value φ hn x y) v
  have h2 := (FinPlace.isIntegral_iff _).mp (clear_value φ hn y x) v
  rw [he] at h2
  rw [mul_max_of_nonneg _ _ (v.abv.nonneg _),← map_mul,← map_mul]
  apply le_antisymm (max_le h1 h2)
  by_cases hp : v.resPrime.val ∣ D
  · obtain ⟨w,hw⟩ := (clear hn x y _).mp (dvd_refl _)
    have hv : ((2*w.re : ℤ) : RingOfIntegers F) ∉ v.asIdeal := by
      rw [v.intCast_mem]
      exact primitive hn x y w hw v.resPrime.property hp
    have ht : v.abv ((2*w.re : ℤ) : F) = 1 := by
      simpa only [RingOfIntegers.coe_eq_algebraMap,map_intCast] using (v.abv_eq_one_iff _).mpr hv
    have hw' := eval_clear φ hn y x _ (clear_star hn x y w hw)
    rw [he] at hw'
    have he' : φ w + φ (star w) = ((2*w.re : ℤ) : F) := by
      rw [← map_add,← map_intCast φ]
      congr 1
      ext <;> simp
      ring
    rw [eval_clear φ hn x y w hw,hw',← ht,← he']
    exact v.isNonarchimedean _ _
  · have hu : v.abv (D : F) = 1 := by
      have h : (D : RingOfIntegers F) ∉ v.asIdeal := by rwa [v.natCast_mem]
      simpa using (v.abv_eq_one_iff _).mpr h
    have hr : v.abv (ratio φ x y) = 1 := unit_off φ hn x y (Place.fin v) v.resPrime rfl
      (fun h => hp (Nat.mem_primeFactors.mp h).2.1)
    apply le_max_of_le_left
    change 1 ≤ v.abv ((D : F)*_)
    rw [map_mul,hu,hr,one_mul]

theorem local_gain (hn : 0 < n) (x y : Circle n) (v : Place F) :
    gain v (ratio φ x y) + gain v (ratio φ y x) =
      gain v (denominator (point x) (point y) : F)⁻¹ := by
  let D := denominator (point x) (point y)
  have hD : 0 < D := denominator_pos hn y.property _
  have hd : (D : F) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hx : ratio φ x y ≠ 0 := div_ne_zero (value_ne φ hn _) (value_ne φ hn _)
  have hy : ratio φ y x ≠ 0 := div_ne_zero (value_ne φ hn _) (value_ne φ hn _)
  have hprod : v.abv (ratio φ x y) * v.abv (ratio φ y x) = 1 := by
    rw [← map_mul,ratio,ratio,div_mul_div_cancel₀ (value_ne φ hn y),
      div_self (value_ne φ hn x),map_one]
  unfold gain
  rw [← Real.log_mul (lt_max_of_lt_right zero_lt_one).ne' (lt_max_of_lt_right zero_lt_one).ne',
    max_one _ _ (v.abv.nonneg _) (v.abv.nonneg _) hprod, map_inv₀]
  congr 1
  cases v with
  | fin v =>
    have hd' : v.abv (D : F) ≤ 1 := by simpa using v.abv_le_one (D : RingOfIntegers F)
    change max (v.abv _) (v.abv _) = max (v.abv (D : F))⁻¹ 1
    rw [max_eq_left (one_le_inv₀ (v.abv.pos hd) |>.mpr hd')]
    apply mul_left_cancel₀ (v.abv.pos hd).ne'
    rw [mul_inv_cancel₀ (v.abv.pos hd).ne']
    exact local_primitive φ hn x y v
  | inf w =>
    have hr (x y : Circle n) : (Place.inf w).abv (ratio φ x y) = 1 := by
      have hn' : w (value φ x) = w (value φ y) := by
        exact (sq_eq_sq₀ (show 0 ≤ w (value φ x) from w.1.nonneg _)
          (show 0 ≤ w (value φ y) from w.1.nonneg _)).mp
            ((inf_norm φ w x).trans (inf_norm φ w y).symm)
      change w (value φ x / value φ y) = 1
      rw [map_div₀,hn',div_self (show w (value φ y) ≠ 0 from (w.1.pos (value_ne φ hn y)).ne')]
    have hv : 1 ≤ (D : ℝ) := by exact_mod_cast hD
    rw [hr,hr,max_self]
    change 1 = max (w (D : F))⁻¹ 1
    rw [w.map_natCast,max_eq_right (inv_le_one_of_one_le₀ hv)]

/-- Exact comparison with the absolute logarithmic Weil height used by OAI,
in every number field admitting the Gaussian embedding. -/
theorem height_ratio (hn : 0 < n) (x y : Circle n) :
    height (ratio φ x y) = circleDistance (point x) (point y) := by
  let D := denominator (point x) (point y)
  have hD : 0 < D := denominator_pos hn y.property _
  have hs := (gain_sum (ratio φ x y)).add (gain_sum (ratio φ y x))
  simp only [← mul_add,local_gain φ hn x y] at hs
  have he := hs.unique (gain_sum (D : F)⁻¹)
  have hr : ratio φ y x = (ratio φ x y)⁻¹ := by rw [ratio,ratio,inv_div]
  have hh : height (D : F) = Real.log D := by
    rw [← Int.cast_natCast,height_intCast]
    simp [max_eq_right (show (1:ℝ) ≤ D by exact_mod_cast hD)]
  rw [hr,height_inv,height_inv,hh] at he
  change _ = Real.log D / 2
  linarith

end Bourgain.Gauss
