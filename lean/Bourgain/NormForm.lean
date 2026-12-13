import Bourgain.Conclusion

noncomputable section
open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate ENNReal
namespace Bourgain

theorem series_parseval {ι : Type} [Fintype ι] {v : ι → Freq}
    (hv : Function.Injective v) (a : ι → ℂ) :
    lpNorm (series v a) 2 volume = Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
  have he : (∫ t : Torus, ‖series v a t‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [parseval_collisions,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h => ite_eq_right (fun e => h (hv e).symm)),
      ite_eq_left rfl,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    (series_continuous v a).aestronglyMeasurable,Real.sqrt_eq_rpow]
  norm_num [he,one_div]

theorem bourgain_norm (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℂ,
      lpNorm (series point a) (ENNReal.ofReal p) volume ≤
        C * lpNorm (series point a) 2 volume := by
  obtain ⟨C,hC,h⟩ := bourgain p hp
  refine ⟨C,hC,fun n hn a => ?_⟩
  rw [series_parseval (point_circle hn).injective]
  exact h n hn a

/-- Direct statement in terms of the integral of the Fourier polynomial.
No project-specific predicate figures in the statement. -/
theorem bourgain_integral (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n →
      ∀ v : ι → Fin 2 → ℤ, Function.Injective v →
      (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = (n : ℤ)) → ∀ a : ι → ℂ,
        (∫ t : UnitAddTorus (Fin 2), ‖∑ i, a i * mFourier (v i) t‖ ^ p) ^ p⁻¹ ≤
          C * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
  obtain ⟨C,hC,h⟩ := theoremA p hp
  refine ⟨C,hC,fun ι _ n hn v hv he a => ?_⟩
  have hh := h ι n v ⟨hn,hv,he⟩ a
  have hpos := zero_lt_one.trans_le hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hpos).ne'
    ENNReal.ofReal_ne_top (series_continuous v a).aestronglyMeasurable,
    ENNReal.toReal_ofReal hpos.le] at hh
  exact hh

end Bourgain
