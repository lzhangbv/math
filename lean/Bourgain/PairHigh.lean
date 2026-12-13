import Bourgain.PairEndpoints

/-! The upper even endpoint for the lifted operator on a subset of cells. -/
noncomputable section
open Finset MeasureTheory UnitAddTorus
open scoped BigOperators
namespace Bourgain
variable {ι J : Type} [Fintype ι] [Fintype J]

theorem series_rows (v : ι → Freq) (f g : J → ι → ℝ) (t : Torus) :
    series (firstPair v) (fun p => ((∑ j, f j p.1 * g j p.2 : ℝ) : ℂ)) t =
    ∑ j, series v (fun i => (f j i : ℂ)) t * series v (fun i => (g j i : ℂ)) t := by
  unfold series
  simp only [Complex.ofReal_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun l _ => ?_
  simp only [firstPair,mFourier_add,Complex.ofReal_mul]
  ring

theorem norm_prod_pow (f g : ℂ) (q : ℕ) :
    ‖f*g‖ ^ q ≤ (‖f‖ ^ (2*q) + ‖g‖ ^ (2*q))/2 := by
  rw [norm_mul,mul_pow,two_mul,pow_add,pow_add]
  nlinarith [sq_nonneg (‖f‖ ^ q - ‖g‖ ^ q)]

theorem rows_even_le {q : ℕ} (hq : 0 < q) (f g : J → Torus → ℂ)
    (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j)) {M : ℝ}
    (ef : ∀ j, (∫ t, ‖f j t‖ ^ (2*q)) ≤ M)
    (eg : ∀ j, (∫ t, ‖g j t‖ ^ (2*q)) ≤ M) :
    (∫ t, ‖∑ j, f j t * g j t‖ ^ q) ≤ (Fintype.card J : ℝ) ^ q * M := by
  let B (j : J) (t : Torus) := (‖f j t‖ ^ (2*q) + ‖g j t‖ ^ (2*q))/2
  have i1 (j : J) : Integrable (fun t => ‖f j t‖ ^ (2*q)) volume :=
    ((hf j).norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 (j : J) : Integrable (fun t => ‖g j t‖ ^ (2*q)) volume :=
    ((hg j).norm.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iB (j : J) (_ : j ∈ univ) : Integrable (B j) volume := ((i1 j).add (i2 j)).div_const _
  have hB (j : J) (_ : j ∈ univ) : (∫ t, B j t) ≤ M := by
    unfold B
    rw [integral_div,integral_add (i1 j) (i2 j)]
    linarith [ef j,eg j]
  have pointwise (t : Torus) :
      ‖∑ j, f j t * g j t‖ ^ q ≤ (Fintype.card J : ℝ)^(q-1) * ∑ j, B j t := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) q).trans
    have hh := pow_sum_le_card_mul_sum_pow (s := univ)
      (fun (j : J) _ => norm_nonneg (f j t * g j t)) (q-1)
    rw [Nat.sub_add_cancel hq,card_univ] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => norm_prod_pow (f j t) (g j t) q) (by positivity))
  calc
    _ ≤ ∫ t, (Fintype.card J : ℝ)^(q-1) * ∑ j, B j t := by
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by dsimp; positivity)
        ((integrable_finsetSum _ iB).const_mul _) (Filter.Eventually.of_forall pointwise)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ iB]
      have hh := sum_le_card_nsmul univ _ M hB
      rw [card_univ,nsmul_eq_mul] at hh
      refine (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤
        (Fintype.card J : ℝ)^(q-1))).trans_eq ?_
      rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hq]

theorem pair_series_high {s : Finset LiftFreq} {r k : ℕ} (hk : 0 < k)
    (a : FiniteCondition r) (v : ι → Freq) (f g : J → ι → ℝ)
    (hf : ∀ j i, 0 ≤ f j i) (hg : ∀ j i, 0 ≤ g j i)
    {M : ℝ} (ef : ∀ j, energy (2*k) v (f j) ≤ M) (eg : ∀ j, energy (2*k) v (g j) ≤ M)
    (hs : spectrum k (outputFreq a v) ⊆ s) :
    (𝔼 ω : Sample s, ‖pairSeries a v (fun p => ∑ j, f j p.1 * g j p.2) ω‖ ^ (2*k)) ≤
      ((delta r : ℝ) * Fintype.card J) ^ (2*k) * M := by
  let w (p : ι × ι) := ∑ j, f j p.1 * g j p.2
  have hw (p : ι × ι) : 0 ≤ w p := sum_nonneg fun j _ => mul_nonneg (hf _ _) (hg _ _)
  refine (pair_project k a v w hw hs).trans ?_
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [energy_integral]
  unfold w
  simp_rw [series_rows]
  exact rows_even_le (by omega : 0 < 2*k)
    (fun j => series v (fun i => (f j i : ℂ))) (fun j => series v (fun i => (g j i : ℂ)))
    (fun _ => series_continuous _ _) (fun _ => series_continuous _ _)
    (fun j => (energy_integral (2*k) v (f j)).symm.le.trans (ef j))
    (fun j => (energy_integral (2*k) v (g j)).symm.le.trans (eg j))

end Bourgain
