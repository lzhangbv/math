import DirectedKTV.Polynomial

/-! Translation of the counting-measure comparison into (2.1).
Only ordered pairs in each action relation are summed. -/
noncomputable section
namespace Q8.Rev
open DirectedMix Finset
open scoped Classical
variable {S : Type} [Fintype S]

def mean (f : S → ℝ) := (∑ x, f x) / Fintype.card S
def variance (f : S → ℝ) :=
  (∑ x, (f x - mean f)^2) / Fintype.card S
def dirichlet (A : S → S → Prop) (f : S → ℝ) :=
  (∑ x, ∑ y, if A x y then diff f x y else 0) / (2 * (Fintype.card S:ℝ))

theorem variance_sum (f : S → ℝ) :
    variance f = (∑ x, ∑ y, diff f x y) / (2 * (Fintype.card S:ℝ)^2) := by
  by_cases he : Nonempty S
  · have hn : (Fintype.card S:ℝ) ≠ 0 := by positivity
    let g := fun x => f x - mean f
    have h : ∑ x, g x = 0 := by
      simp only [g,mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hn,sub_self]
    have e (x y : S) : diff f x y = diff g x y := by unfold diff g; ring
    simp_rw [e]
    rw [sum_diff g h]
    change norm2 g / Fintype.card S = _
    field_simp
  have hem := not_nonempty_iff.mp he
  simp [variance]

theorem normalize {A B : S → S → Prop} {n : ℕ} (f : S → ℝ)
    (bound : (∑ u, ∑ v, diff f u v) ≤ (Fintype.card S:ℝ) *
      (40000*(n:ℝ)^5 * (∑ u, ∑ v, if A u v then diff f u v else 0) +
       192*(n:ℝ)^3 * (∑ u, ∑ v, if B u v then diff f u v else 0))) :
    variance f ≤ 40000*(n:ℝ)^5 * dirichlet A f + 192*(n:ℝ)^3 * dirichlet B f := by
  rw [variance_sum]
  apply (div_le_div_of_nonneg_right bound (by positivity : 0 ≤ 2 * (Fintype.card S:ℝ)^2)).trans
  by_cases hn : (Fintype.card S:ℝ) = 0
  · simp [dirichlet,hn]
  unfold dirichlet
  apply le_of_eq
  field_simp

theorem normalize_four {A : S → S → Prop} {n : ℕ} (f : S → ℝ)
    (bound : (∑ u, ∑ v, diff f u v) ≤ (Fintype.card S:ℝ) *
      (40000*(n:ℝ)^5 * (∑ u, ∑ v, if A u v then diff f u v else 0))) :
    variance f ≤ 40000*(n:ℝ)^5 * dirichlet A f := by
  have h := normalize (A:=A) (B:=fun _ _ => False) (n:=n) f (by simpa using bound)
  simpa [dirichlet] using h
end Q8.Rev
