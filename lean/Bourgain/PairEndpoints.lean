import Bourgain.Quadrature
import Bourgain.Extremizer
import Mathlib.Algebra.Order.Chebyshev

noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped BigOperators Classical
namespace Bourgain
variable {ι J : Type} [Fintype ι] {s : Finset LiftFreq} {r n : ℕ}

abbrev Output (a : FiniteCondition r) (v : ι → Freq) :=
  Σ p : ι × ι, ↥(a.values (v p.1) (v p.2))

def outputFreq (a : FiniteCondition r) (v : ι → Freq) (o : Output a v) : LiftFreq :=
  (v o.1.1 + v o.1.2,-o.2.val)

def pairSeries (a : FiniteCondition r) (v : ι → Freq) (w : ι × ι → ℝ) (ω : Sample s) :=
  liftSeries (outputFreq a v) (fun o => w o.1) ω

theorem intersect_sum (u v : Freq) (S T : Finset ℂ) (c : ℝ) :
    (∑ z : ↥S, ∑ y : ↥T, if ((u,-z.val) : LiftFreq) = (v,-y.val) then c else 0) =
      (↑(if u = v then (S ∩ T).card else 0) : ℝ) * c := by
  simp only [Prod.mk.injEq,neg_inj]
  by_cases h : u = v
  · simp only [h,true_and,↓reduceIte]
    have he (z : ↥S) : (∑ y : ↥T, if z.val = y.val then c else 0) = if z.val ∈ T then c else 0 := by
      rw [sum_coe_sort T (fun y => if z.val = y then c else 0),sum_ite_eq]
    simp_rw [he]
    rw [sum_coe_sort S (fun z => if z ∈ T then c else 0),← sum_filter,filter_mem_eq_inter,
      sum_const,nsmul_eq_mul]
  · simp [h]

theorem pair_series_sq (a : FiniteCondition r) (v : ι → Freq) (w : ι × ι → ℝ)
    (hs : ∀ i j, outputFreq a v i - outputFreq a v j ∈ s) :
    (𝔼 ω : Sample s, ‖pairSeries a v w ω‖ ^ 2) = pairMass a v w := by
  unfold pairSeries pairMass
  rw [lift_parseval _ _ hs,Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [Fintype.sum_sigma]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  unfold common outputFreq
  exact intersect_sum (v p.1 + v p.2) (v q.1 + v q.2) (a.values (v p.1) (v p.2))
    (a.values (v q.1) (v q.2)) (w p * w q)

theorem pair_series_L2 [Fintype J] (a : FiniteCondition r) {v : ι → Freq} (hv : OnCircle n v)
    (f g : J → ι → ℝ) (hf : ∀ j, ∑ i, f j i ^ 2 = 1) (hg : ∀ j, ∑ i, g j i ^ 2 = 1)
    (hd : ∀ i j k, f j i ≠ 0 → f k i ≠ 0 → j = k)
    (hs : ∀ i j, outputFreq a v i - outputFreq a v j ∈ s) :
    (𝔼 ω : Sample s, ‖pairSeries a v (fun p => ∑ j, f j p.1 * g j p.2) ω‖ ^ 2) ≤
      2 * delta r * Fintype.card J := by
  rw [pair_series_sq a v _ hs]
  simpa using pair_L2 a hv (fun _ : J => (1 : ℂ)) f g hf hg hd

theorem energy_integral (k : ℕ) (v : ι → Freq) (w : ι → ℝ) :
    energy k v w = ∫ t : Torus, ‖series v (fun i => (w i : ℂ)) t‖ ^ (2*k) := by
  have he := parseval_collisions (tupleSum k v) (tupleProd k (fun i => (w i : ℂ)))
  simp_rw [← series_pow,norm_pow,← pow_mul,Nat.mul_comm k 2] at he
  apply Complex.ofReal_injective
  rw [he]
  simp only [energy,collisions,Complex.ofReal_sum,tupleProd]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split <;> simp

def firstPair (v : ι → Freq) (p : ι × ι) := v p.1 + v p.2

theorem collapse_outputs (k : ℕ) (a : FiniteCondition r) (v : ι → Freq) (w : ι × ι → ℝ) :
    energy k (Prod.fst ∘ outputFreq a v) (fun o => w o.1) =
      energy k (firstPair v) (fun p => (a.values (v p.1) (v p.2)).card * w p) := by
  rw [energy_integral,energy_integral]
  congr 1
  ext t
  have he :
      series (Prod.fst ∘ outputFreq a v) (fun o => (w o.1 : ℂ)) t =
        series (firstPair v) (fun p => (↑((a.values (v p.1) (v p.2)).card * w p) : ℂ)) t := by
    unfold series
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun p _ => ?_
    simp only [Function.comp_apply,outputFreq,firstPair,sum_const,card_univ,Fintype.card_coe,
      nsmul_eq_mul, Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  rw [he]

theorem pair_project (k : ℕ) (a : FiniteCondition r) (v : ι → Freq) (w : ι × ι → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hs : spectrum k (outputFreq a v) ⊆ s) :
    (𝔼 ω : Sample s, ‖pairSeries a v w ω‖ ^ (2*k)) ≤
      (delta r : ℝ) ^ (2*k) * energy k (firstPair v) w := by
  refine (lift_even_majorant k (outputFreq a v) _ (fun o => hw o.1) hs).trans ?_
  rw [collapse_outputs,← energy_scale]
  refine energy_embed k id Function.injective_id (fun _ => rfl)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hw i))
    (fun i => mul_nonneg (Nat.cast_nonneg _) (hw i)) (fun p => ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (a.cap _ _)) (hw _)

end Bourgain
