import Bourgain.Cover

/-! The exact finite Parseval sum for the lifted pair operator, §5. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {r n : ℕ} {ι : Type} [Fintype ι] {v : ι → Freq}

/-- Number of common second frequencies for a fixed first frequency.
The sign of the second coordinate does not change equality. -/
def common (a : FiniteCondition r) (v : ι → Freq) (p q : ι × ι) : ℕ :=
  if v p.1 + v p.2 = v q.1 + v q.2 then
    (a.values (v p.1) (v p.2) ∩ a.values (v q.1) (v q.2)).card else 0

def pairMass (a : FiniteCondition r) (v : ι → Freq) (w : ι × ι → ℝ) : ℝ :=
  ∑ p, ∑ q, (common a v p q : ℝ) * (w p * w q)

omit [Fintype ι] in
theorem common_comm (a : FiniteCondition r) (v : ι → Freq) (p q : ι × ι) :
    common a v p q = common a v q p := by
  unfold common
  rw [inter_comm]
  simp only [eq_comm (a := v p.1 + v p.2)]

theorem common_row_le (a : FiniteCondition r) (hv : OnCircle n v) (p : ι × ι) :
    ∑ q, (common a v p q : ℝ) ≤ 2 * delta r := by
  calc
    _ ≤ ∑ q : ι × ι, ((if p = q then (delta r : ℝ) else 0) +
          (if p.swap = q then (delta r : ℝ) else 0)) := by
      refine sum_le_sum fun q _ => ?_
      have h1 : 0 ≤ (if p = q then (delta r : ℝ) else 0) := by split <;> positivity
      have h2 : 0 ≤ (if p.swap = q then (delta r : ℝ) else 0) := by split <;> positivity
      unfold common
      split
      next h =>
        by_cases hs : v p.1 + v p.2 = 0
        · rw [a.vanish _ _ hs, empty_inter, card_empty, Nat.cast_zero]
          exact add_nonneg h1 h2
        have hb : (↑(a.values (v p.1) (v p.2) ∩ a.values (v q.1) (v q.2)).card : ℝ) ≤
            delta r := by exact_mod_cast (card_le_card inter_subset_left).trans (a.cap _ _)
        apply hb.trans
        rcases hv.pair_unique h hs with ⟨hi,hj⟩|⟨hi,hj⟩
        · rw [ite_eq_left (show p = q from Prod.ext hi hj)]
          exact le_add_of_nonneg_right h2
        · rw [ite_eq_left (show p.swap = q from Prod.ext hj hi)]
          exact le_add_of_nonneg_left h1
      next => simpa using add_nonneg h1 h2
    _ = _ := by simp [sum_add_distrib, two_mul]

theorem pairMass_le (a : FiniteCondition r) (hv : OnCircle n v) (w : ι × ι → ℝ) :
    pairMass a v w ≤ 2 * delta r * ∑ p, w p ^ 2 := by
  let A (p q : ι × ι) := (common a v p q : ℝ) * w p ^ 2
  have ha : ∑ p, ∑ q, A p q ≤ 2 * delta r * ∑ p, w p ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p _ => ?_
    unfold A
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (common_row_le a hv p) (sq_nonneg _)
  have ha' : ∑ p, ∑ q, A q p ≤ 2 * delta r * ∑ p, w p ^ 2 := by rw [sum_comm]; exact ha
  calc
    _ ≤ ∑ p, ∑ q, (A p q + A q p) / 2 := by
      refine sum_le_sum fun p _ => sum_le_sum fun q _ => ?_
      unfold A
      rw [common_comm a v q p]
      have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (common a v p q))
        (sq_nonneg (w p - w q))
      linarith
    _ ≤ _ := by simp_rw [← sum_div, sum_add_distrib]; linarith

variable {J : Type} [Fintype J]

/-- Squared weights separate exactly because the first-row supports are disjoint.
Only one row needs the disjointness assumption. -/
theorem disjoint_pair_weights (γ : J → ℂ) (f g : J → ι → ℝ)
    (hf : ∀ j, ∑ i, f j i ^ 2 = 1) (hg : ∀ j, ∑ i, g j i ^ 2 = 1)
    (hd : ∀ i j k, f j i ≠ 0 → f k i ≠ 0 → j = k) :
    (∑ p : ι × ι, (∑ j, ‖γ j‖ * f j p.1 * g j p.2) ^ 2) = ∑ j, ‖γ j‖ ^ 2 := by
  have one (p : ι × ι) :
      (∑ j, ‖γ j‖ * f j p.1 * g j p.2) ^ 2 =
      ∑ j, ‖γ j‖ ^ 2 * f j p.1 ^ 2 * g j p.2 ^ 2 := by
    by_cases h : ∃ j, f j p.1 ≠ 0
    · obtain ⟨j,hj⟩ := h
      have e (k : J) (_ : k ∈ univ) (hk : k ≠ j) : f k p.1 = 0 :=
        by_contra fun h => hk (hd p.1 k j h hj)
      rw [sum_eq_single j (fun k h hk => by simp [e k h hk]) (by simp)]
      rw [sum_eq_single j (fun k h hk => by simp [e k h hk]) (by simp)]
      simp only [mul_pow]
    · have he : ∀ i, f i p.1 = 0 := fun i => by_contra (not_exists.mp h i)
      simp [he]
  simp_rw [one]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hg, mul_one, ← Finset.mul_sum, hf, mul_one]

/-- The squared L² pair estimate in §5, expressed as the sum over equal output
frequencies. Complex test coefficients enter through their absolute values. -/
theorem pair_L2 (a : FiniteCondition r) (hv : OnCircle n v) (γ : J → ℂ)
    (f g : J → ι → ℝ) (hf : ∀ j, ∑ i, f j i ^ 2 = 1) (hg : ∀ j, ∑ i, g j i ^ 2 = 1)
    (hd : ∀ i j k, f j i ≠ 0 → f k i ≠ 0 → j = k) :
    pairMass a v (fun p => ∑ j, ‖γ j‖ * f j p.1 * g j p.2) ≤
      2 * delta r * ∑ j, ‖γ j‖ ^ 2 := by
  exact (pairMass_le a hv _).trans_eq
    (congrArg (fun t : ℝ => 2 * delta r * t) (disjoint_pair_weights γ f g hf hg hd))

end Bourgain
