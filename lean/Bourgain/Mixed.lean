import Bourgain.Fourier
import Mathlib.Analysis.MeanInequalities

/-! A scalar interpolation argument for indicators of arbitrary sets of cells.
The two powers of G and all tail factors enter one weighted AM-GM inequality. -/
noncomputable section
open Finset MeasureTheory
namespace Bourgain

variable {I : Type} [Fintype I] {m q : ℕ} {θ τ : ℝ}

theorem mixed_pointwise (hm : 0 < m) (ht : 0 ≤ θ) (hu : 0 ≤ τ)
    (hpow : 2*θ + q*τ = 1)
    (hsum : θ + τ + Fintype.card I * (m : ℝ)⁻¹ = 1)
    {g a b : ℝ} (hg : 0 ≤ g) (ha : 0 < a) (hb : 0 < b)
    (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (g / (a ^ (2*θ) * b ^ (q*τ : ℝ))) * ∏ i, f i ≤
    θ * (g/a)^2 + τ * (g/b)^q + ∑ i, (m : ℝ)⁻¹ * f i ^ m := by
  let w : Bool ⊕ I → ℝ := Sum.elim (fun u => if u then θ else τ) (fun _ => (m : ℝ)⁻¹)
  let z : Bool ⊕ I → ℝ := Sum.elim (fun u => if u then (g/a)^2 else (g/b)^q) (fun i => f i ^ m)
  have hw (i : Bool ⊕ I) (_ : i ∈ univ) : 0 ≤ w i := by
    rcases i with (_|_)|i <;> simp [w,ht,hu]
  have hz (i : Bool ⊕ I) (_ : i ∈ univ) : 0 ≤ z i := by
    rcases i with (_|_)|i
    · exact pow_nonneg (div_nonneg hg hb.le) q
    · exact sq_nonneg _
    · exact pow_nonneg (hf i) _
  have hw' : ∑ i, w i = 1 := by
    simpa [Fintype.sum_sum_type,Fintype.sum_bool,w] using hsum
  have he := Real.geom_mean_le_arith_mean_weighted univ w z hw hw' hz
  have hfi (i : I) : (f i ^ m) ^ (m : ℝ)⁻¹ = f i := Real.pow_rpow_inv_natCast (hf i) hm.ne'
  simp only [Fintype.prod_sum_type, Fintype.prod_bool, Fintype.sum_sum_type,
    Fintype.sum_bool, w,z,Sum.elim_inl,Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,hfi] at he
  have hh : ((g/a)^2)^θ * ((g/b)^q)^τ = g / (a ^ (2*θ) * b ^ (q*τ : ℝ)) := by
    rw [← Real.rpow_natCast_mul (div_nonneg hg ha.le),← Real.rpow_natCast_mul (div_nonneg hg hb.le),
      Real.div_rpow hg ha.le, Real.div_rpow hg hb.le, div_mul_div_comm,
      ← Real.rpow_add_of_nonneg hg (by positivity) (by positivity)]
    norm_num
    rw [hpow,Real.rpow_one]
  rw [hh] at he
  exact he

/-- Scalar interpolation and the final product estimate. Inputs are moments
of G at 2 and q, and moments of the individual normalized tail factors at m. -/
theorem mixed_integral {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (hm : 0 < m) (ht : 0 ≤ θ) (hu : 0 ≤ τ) (hpow : 2*θ + q*τ = 1)
    (hsum : θ + τ + Fintype.card I * (m : ℝ)⁻¹ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Z → ℝ) (f : I → Z → ℝ) (hg : ∀ x, 0 ≤ g x) (hf : ∀ i x, 0 ≤ f i x)
    (ig : Integrable (fun x => g x ^ 2) μ) (iq : Integrable (fun x => g x ^ q) μ)
    (ih : ∀ i, Integrable (fun x => f i x ^ m) μ)
    (hg2 : ∫ x, g x ^ 2 ∂μ ≤ a ^ 2) (hgq : ∫ x, g x ^ q ∂μ ≤ b ^ q)
    (hfm : ∀ i, ∫ x, f i x ^ m ∂μ ≤ 1) :
    (∫ x, g x * ∏ i, f i x ∂μ) ≤ a ^ (2*θ) * b ^ (q*τ : ℝ) := by
  let A (x : Z) := θ * ((g x / a)^2)
  let B (x : Z) := τ * ((g x / b)^q)
  let F (i : I) (x : Z) := (m : ℝ)⁻¹ * f i x ^ m
  have iA : Integrable A μ := by
    simp only [A,div_pow]; exact (ig.div_const _).const_mul _
  have iB : Integrable B μ := by
    simp only [B,div_pow]; exact (iq.div_const _).const_mul _
  have iF (i : I) (_ : i ∈ univ) : Integrable (F i) μ := (ih i).const_mul _
  have hA : ∫ x, A x ∂μ ≤ θ := by
    simp only [A,div_pow,integral_const_mul,integral_div]
    exact mul_le_of_le_one_right ht ((div_le_one (by positivity)).mpr hg2)
  have hB : ∫ x, B x ∂μ ≤ τ := by
    simp only [B,div_pow,integral_const_mul,integral_div]
    exact mul_le_of_le_one_right hu ((div_le_one (by positivity)).mpr hgq)
  have hF (i : I) (_ : i ∈ univ) : (∫ x, F i x ∂μ) ≤ (m : ℝ)⁻¹ := by
    unfold F
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (by positivity) (hfm i)
  rw [← div_le_one (by positivity : 0 < a^(2*θ)*b^((q : ℝ)*τ)), ← integral_div]
  calc
    _ ≤ ∫ x, (A x + B x + ∑ i, F i x) ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
        div_nonneg (mul_nonneg (hg x) (prod_nonneg fun i _ => hf i x)) (by positivity))
        ((iA.add iB).add (integrable_finsetSum _ iF)) (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← div_mul_eq_mul_div]
      exact mixed_pointwise hm ht hu hpow hsum (hg x) ha hb (fun i => f i x) (fun i => hf i x)
    _ ≤ _ := by
      rw [integral_add (show Integrable (fun x => A x + B x) μ from iA.add iB) (integrable_finsetSum _ iF), integral_add iA iB,
        integral_finsetSum _ iF]
      have hh := sum_le_sum hF
      rw [sum_const,card_univ,nsmul_eq_mul] at hh
      exact (add_le_add (add_le_add hA hB) hh).trans_eq hsum

end Bourgain
