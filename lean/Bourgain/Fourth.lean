import Bourgain.Pair

noncomputable section
namespace Bourgain
open Finset
variable {ι : Type} [Fintype ι] {n : ℕ} {v : ι → Freq}

def antipodal (v : ι → Freq) (b : ι → ℝ) (p : ι × ι) :=
  if v p.1 + v p.2 = 0 then b p.1 * b p.2 else 0

theorem antipodal_sum_le (hv : OnCircle n v) (b : ι → ℝ) :
    (∑ p, antipodal v b p) ≤ ∑ i, b i ^ 2 := by
  classical
  let f (i j : ι) := if v i + v j = 0 then b i ^ 2 else 0
  have row (i : ι) : ∑ j, f i j ≤ b i ^ 2 := by
    by_cases h : ∃ j, v i + v j = 0
    · obtain ⟨j,hj⟩ := h
      rw [sum_eq_single j]
      · simp [f,hj]
      · intro l _ hl
        have hn : v i + v l ≠ 0 := fun h => hl (hv.injective (add_left_cancel (h.trans hj.symm)))
        simp [f, hn]
      · simp
    · simp [f, not_exists.mp h, sq_nonneg]
  have total : ∑ i, ∑ j, f i j ≤ ∑ i, b i ^ 2 := sum_le_sum fun i _ => row i
  have total' : ∑ i, ∑ j, f j i ≤ ∑ i, b i ^ 2 := by rw [sum_comm]; exact total
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simp only [antipodal, f, add_comm (v j) (v i)]
      split <;> nlinarith [sq_nonneg (b i - b j)]
    _ ≤ _ := by simp_rw [← sum_div, sum_add_distrib]; linarith

theorem pair_energy_le (hv : OnCircle n v) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    collisions (fun p : ι × ι => v p.1 + v p.2) (fun p => b p.1 * b p.2) ≤
      3 * (∑ i, b i ^ 2) ^ 2 := by
  classical
  let w (p : ι × ι) := b p.1 * b p.2
  let s (p : ι × ι) := v p.1 + v p.2
  have hz (p : ι × ι) : 0 ≤ antipodal v b p := by
    unfold antipodal
    split
    · exact mul_nonneg (hb _) (hb _)
    · exact le_rfl
  have pt (p q : ι × ι) :
      (if s p = s q then w p * w q else 0) ≤
      (if p = q then w p ^ 2 else 0) + (if p.swap = q then w p ^ 2 else 0) +
      antipodal v b p * antipodal v b q := by
    have h1 : 0 ≤ (if p = q then w p ^ 2 else 0) := by split <;> positivity
    have h2 : 0 ≤ (if p.swap = q then w p ^ 2 else 0) := by split <;> positivity
    have h3 := mul_nonneg (hz p) (hz q)
    by_cases h : s p = s q
    · rw [ite_eq_left h]
      by_cases hs : s p = 0
      · have hp : antipodal v b p = w p := ite_eq_left hs
        have hq : antipodal v b q = w q := ite_eq_left (h.symm.trans hs)
        rw [hp,hq]
        linarith
      · rcases hv.pair_unique h hs with ⟨hu,hv⟩|⟨hu,hv⟩
        · have he : p = q := Prod.ext hu hv
          rw [ite_eq_left he, ← he, ← sq]
          subst q
          linarith
        · have he : p.swap = q := Prod.ext hv hu
          have hh : w q = w p := by rw [← he]; exact mul_comm _ _
          rw [ite_eq_left he, hh, ← sq]
          linarith
    · rw [ite_eq_right h]
      exact add_nonneg (add_nonneg h1 h2) h3
  have hw : ∑ p, w p ^ 2 = (∑ i, b i ^ 2) ^ 2 := by
    rw [Fintype.sum_prod_type, sq (∑ i, b i ^ 2), Finset.sum_mul]
    simp only [w, mul_pow, Finset.mul_sum]
  have ha := antipodal_sum_le hv b
  have hb' : 0 ≤ ∑ p, antipodal v b p := sum_nonneg fun i _ => hz i
  refine (sum_le_sum fun p _ => sum_le_sum fun q _ => pt p q).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← Finset.mul_sum,
    ← Finset.sum_mul, hw]
  nlinarith [pow_le_pow_left₀ hb' ha 2]

theorem fourth_moment (hv : OnCircle n v) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    energy 2 v b ≤ 3 * (∑ i, b i ^ 2) ^ 2 := by
  refine le_of_eq_of_le ?_ (pair_energy_le hv b hb)
  unfold energy collisions
  refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun p => ?_
  refine Fintype.sum_equiv (finTwoArrowEquiv ι) _ _ fun q => ?_
  simp only [tupleSum, tupleProd, Fin.sum_univ_two, Fin.prod_univ_two]
  rfl

theorem energyBound_two : EnergyBound 2 := by
  refine ⟨2, by norm_num, fun ι _ n v hv b hb => (fourth_moment hv b hb).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem uniform_through_four {p : ℝ} (hp : p ≤ 4) : UniformAt p :=
  energyBound_two.uniformAt (by decide) (by norm_num; exact hp)

end Bourgain
