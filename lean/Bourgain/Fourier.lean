import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fourier normalization and the even moment expansion on the standard two-torus. -/
noncomputable section
open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate ENNReal

namespace Bourgain

abbrev Freq := Fin 2 → ℤ
abbrev Torus := UnitAddTorus (Fin 2)

-- Match the probability normalization in Mathlib.Analysis.Fourier.AddCircleMulti.
scoped instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def radius (x : Freq) : ℤ := x 0 ^ 2 + x 1 ^ 2

variable {ι : Type} [Fintype ι]

def series (v : ι → Freq) (a : ι → ℂ) (t : Torus) : ℂ :=
  ∑ i, a i * mFourier (v i) t

theorem series_continuous (v : ι → Freq) (a : ι → ℂ) : Continuous (series v a) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (mFourier (v i)).continuous

theorem series_memLp (v : ι → Freq) (a : ι → ℂ) (p : ℝ≥0∞) :
    MemLp (series v a) p volume :=
  (series_continuous v a).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem orthogonality (x y : Freq) :
    (∫ t : Torus, mFourier x t * conj (mFourier y t)) = if x = y then 1 else 0 := by
  simpa only [ContinuousMap.inner_toLp, eq_comm (a := y)] using
    (orthonormal_iff_ite.mp orthonormal_mFourier) y x

theorem parseval_collisions (v : ι → Freq) (a : ι → ℂ) :
    ((∫ t : Torus, ‖series v a t‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, if v i = v j then a i * conj (a j) else 0 := by
  let f (i j : ι) (t : Torus) :=
    (a i * conj (a j)) * (mFourier (v i) t * conj (mFourier (v j) t))
  have hf (i j : ι) : Integrable (f i j) volume := by
    have h : Continuous (f i j) := by unfold f; fun_prop
    exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hex (t : Torus) : ((‖series v a t‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i j t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [series, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold f; ring
  rw [← integral_complex_ofReal]
  simp_rw [hex]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hf i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul, orthogonality]
  split <;> simp

def collisions (v : ι → Freq) (a : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, if v i = v j then a i * a j else 0

theorem integral_sq_le (v : ι → Freq) (a : ι → ℂ) :
    (∫ t : Torus, ‖series v a t‖ ^ 2) ≤ collisions v (fun i => ‖a i‖) := by
  have h := congrArg norm (parseval_collisions v a)
  rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
  rw [h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_)
  refine sum_le_sum fun j _ => ?_
  split <;> simp

def tupleSum (k : ℕ) (v : ι → Freq) (x : Fin k → ι) : Freq := ∑ i, v (x i)
def tupleProd {R : Type} [CommMonoid R] (k : ℕ) (a : ι → R) (x : Fin k → ι) : R :=
  ∏ i, a (x i)

def energy (k : ℕ) (v : ι → Freq) (b : ι → ℝ) : ℝ :=
  collisions (tupleSum k v) (tupleProd k b)

theorem series_pow (v : ι → Freq) (a : ι → ℂ) (k : ℕ) (t : Torus) :
    series v a t ^ k = series (tupleSum k v) (tupleProd k a) t := by
  have h (x : Fin k → ι) (s : Finset (Fin k)) :
      mFourier (∑ i ∈ s, v (x i)) t = ∏ i ∈ s, mFourier (v (x i)) t := by
    induction s using Finset.induction_on with
    | empty => simp [mFourier_zero]
    | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, mFourier_add, ih]
  calc
    _ = ∏ _ : Fin k, ∑ i, a i * mFourier (v i) t := by simp [series]
    _ = _ := by
      rw [Fintype.prod_sum (fun (_ : Fin k) (i : ι) => a i * mFourier (v i) t)]
      exact sum_congr rfl fun x _ => by simp only [tupleProd, tupleSum, h, prod_mul_distrib]

theorem integral_even_le_energy (v : ι → Freq) (a : ι → ℂ) (k : ℕ) :
    (∫ t : Torus, ‖series v a t‖ ^ (2*k)) ≤ energy k v (fun i => ‖a i‖) := by
  have h := integral_sq_le (tupleSum k v) (tupleProd k a)
  simp_rw [← series_pow, norm_pow, ← pow_mul, Nat.mul_comm k 2] at h
  unfold energy tupleProd
  simpa only [tupleProd, norm_prod] using h

end Bourgain
