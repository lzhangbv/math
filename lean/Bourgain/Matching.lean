import Bourgain.PairHigh

/-! Exact correspondence between a lifted zero frequency and one cover
condition. Each matching value is counted once even at a multiple root. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Bourgain
variable {ι : Type} [Fintype ι] {s : Finset LiftFreq} {r : ℕ}

def tailWeight (f : Fin r → ι → ℝ) (x : Fin r → ι) := ∏ i, f i (x i)

def tailFreq (a : FiniteCondition r) (v : ι → Freq) (x : Fin r → ι) : LiftFreq :=
  ∑ i, slope (a.c i) (v (x i))

def tailSeries (a : FiniteCondition r) (v : ι → Freq) (f : Fin r → ι → ℝ)
    (ω : Sample s) := ∏ i, liftSeries (slope (a.c i) ∘ v) (f i) ω

theorem tailSeries_eq (a : FiniteCondition r) (v : ι → Freq) (f : Fin r → ι → ℝ)
    (ω : Sample s) :
    tailSeries a v f ω = liftSeries (tailFreq a v) (tailWeight f) ω := by
  unfold tailSeries liftSeries
  rw [Fintype.prod_sum (fun (i : Fin r) (j : ι) => (f i j : ℂ) *
    phase ω ((slope (a.c i) ∘ v) j))]
  exact sum_congr rfl fun x _ => by
    simp only [tailWeight,tailFreq,phase_sum,prod_mul_distrib,Complex.ofReal_prod,Function.comp_apply]

def matchAt (a : FiniteCondition r) (v : ι → Freq) (p : ι × ι) (x : Fin r → ι) : Prop :=
  v p.1 + v p.2 + tupleSum r v x = 0 ∧ a.form (v ∘ x) ∈ a.values (v p.1) (v p.2)

omit [Fintype ι] in
theorem freq_zero_iff (a : FiniteCondition r) (v : ι → Freq)
    (p : ι × ι) (z : ↥(a.values (v p.1) (v p.2))) (x : Fin r → ι) :
    outputFreq a v ⟨p,z⟩ + tailFreq a v x = 0 ↔
    v p.1 + v p.2 + tupleSum r v x = 0 ∧ a.form (v ∘ x) = z.val := by
  rw [Prod.ext_iff]
  simp only [Prod.fst_add,Prod.snd_add,outputFreq,tailFreq,Prod.fst_sum,Prod.snd_sum,
    slope,Prod.fst_zero,Prod.snd_zero,tupleSum,Direction.form,Function.comp_apply,
    neg_add_eq_zero,eq_comm (a := z.val)]

omit [Fintype ι] in
theorem match_once (a : FiniteCondition r) (v : ι → Freq)
    (p : ι × ι) (x : Fin r → ι) (b : ℝ) :
    (∑ z : ↥(a.values (v p.1) (v p.2)), if outputFreq a v ⟨p,z⟩ + tailFreq a v x = 0
      then b else 0) = if matchAt a v p x then b else 0 := by
  simp only [freq_zero_iff,matchAt]
  by_cases h : v p.1 + v p.2 + tupleSum r v x = 0
  · simp only [h,true_and]
    rw [sum_coe_sort _ (fun z => if a.form (v ∘ x) = z then b else 0), sum_ite_eq]
  · simp [h]

def matchedMass (a : FiniteCondition r) (v : ι → Freq)
    (w : ι × ι → ℝ) (f : Fin r → ι → ℝ) : ℝ :=
  ∑ p, ∑ x, if matchAt a v p x then w p * tailWeight f x else 0

theorem lifted_mean {κ : Type} [Fintype κ] (u : κ → LiftFreq) (b : κ → ℝ)
    (hs : ∀ p, u p ∈ s) :
    (𝔼 ω : Sample s, liftSeries u b ω) = ((∑ p, if u p = 0 then b p else 0 : ℝ) : ℂ) := by
  unfold liftSeries
  rw [expect_sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_expect,quadrature (hs p)]
  split <;> simp

theorem matches_exactly (a : FiniteCondition r) (v : ι → Freq)
    (w : ι × ι → ℝ) (f : Fin r → ι → ℝ)
    (hs : ∀ p x, outputFreq a v p + tailFreq a v x ∈ s) :
    (𝔼 ω : Sample s, pairSeries a v w ω * tailSeries a v f ω) =
      (matchedMass a v w f : ℂ) := by
  unfold pairSeries
  simp_rw [tailSeries_eq, liftSeries_product]
  rw [lifted_mean (fun p : Output a v × (Fin r → ι) => outputFreq a v p.1 +
    tailFreq a v p.2) _ (fun p => hs p.1 p.2)]
  apply congrArg Complex.ofReal
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => match_once a v p x (w p * tailWeight f x)

theorem matches_le (a : FiniteCondition r) (v : ι → Freq)
    (w : ι × ι → ℝ) (f : Fin r → ι → ℝ)
    (hs : ∀ p x, outputFreq a v p + tailFreq a v x ∈ s) :
    matchedMass a v w f ≤
      𝔼 ω : Sample s, ‖pairSeries a v w ω‖ * ‖tailSeries a v f ω‖ := by
  calc
    _ ≤ ‖(matchedMass a v w f : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ _ := by
      rw [← matches_exactly a v w f hs,Fintype.expect_eq_sum_div_card,
        Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
      have hh := norm_sum_le (univ : Finset (Sample s))
        (fun ω => pairSeries a v w ω * tailSeries a v f ω)
      simp only [norm_mul] at hh
      exact div_le_div_of_nonneg_right hh (by positivity)

end Bourgain
