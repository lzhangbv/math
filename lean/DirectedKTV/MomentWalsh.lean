import DirectedKTV.Moments

/-! Fourier-Walsh analysis of a lazy coordinate walk. The state-space
equivalence need not use any particular labeling of the cube. -/
noncomputable section
namespace Q8.Cube
open Finset DirectedMix
variable {k : ℕ} {S : Type} (e : (Fin k → Bool) ≃ S)

def walsh (A : Finset (Fin k)) (x : S) : ℝ := ∏ i ∈ A, spin (e.symm x i)

theorem walsh_toggle (A : Finset (Fin k)) (x : Fin k → Bool) (i : Fin k) :
    walsh e A (e (toggle i x)) - walsh e A (e x) =
      if i ∈ A then (-2)*walsh e A (e x) else 0 := by
  have hspin (j : Fin k) : spin (toggle i x j) =
      spin (x j) * (if j=i then -1 else 1) := by
    by_cases h : j=i
    · subst j
      rw [toggle_self]
      cases x i <;> norm_num [spin]
    · simp [toggle,h]
  simp only [walsh,Equiv.symm_apply_apply,hspin,prod_mul_distrib]
  rw [prod_ite_eq' A i (fun _ => (-1:ℝ))]
  split <;> ring

theorem walsh_sq (A : Finset (Fin k)) (x : S) : walsh e A x ^ 2 = 1 := by
  unfold walsh
  rw [← prod_pow]
  simp [spin_sq]

variable [Fintype S] [DecidableEq S]

theorem walsh_delta (x y : S) :
    ∑ A ∈ (univ : Finset (Fin k)).powerset, walsh e A x * walsh e A y =
      if x=y then (Fintype.card S:ℝ) else 0 := by
  simp only [walsh,← prod_mul_distrib]
  rw [← prod_one_add]
  by_cases h : x = y
  · subst y
    simp only [← sq, spin_sq, prod_const, card_univ, Fintype.card_fin, ite_true]
    rw [← Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    push_cast; norm_num
  simp only [h,↓reduceIte]
  have hh : ∃ i, e.symm x i ≠ e.symm y i := by
    by_contra! hh
    exact h (e.symm.injective (funext hh))
  obtain ⟨i,hi⟩ := hh
  apply prod_eq_zero (mem_univ i)
  cases hx : e.symm x i <;> cases hy : e.symm y i <;> simp [hx,hy] at hi <;> norm_num [spin]

theorem walsh_parseval (f : S → ℝ) :
    ∑ A ∈ (univ : Finset (Fin k)).powerset, (∑ x, f x * walsh e A x)^2 =
       (Fintype.card S:ℝ) * ∑ x, f x ^ 2 := by
  have expand (A : Finset (Fin k)) :
      (∑ x, f x * walsh e A x)^2 =
      ∑ x, ∑ y, f x * f y * (walsh e A x * walsh e A y) := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [expand]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← mul_sum,walsh_delta]
  simp [mul_ite]; ring

omit [DecidableEq S] in
theorem walsh_step (K : Chain S) {p : ℝ}
    (hf : ∀ x i, K.P (e x) (e (toggle i x)) = p)
    (hr : ∀ x y, y ≠ x → (∀ i, y ≠ toggle i x) → K.P (e x) (e y) = 0)
    (A : Finset (Fin k)) (x : S) :
    step K (walsh e A) x = (1-2*p*A.card) * walsh e A x := by
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [step_cube K e hf hr]
  simp_rw [walsh_toggle]
  rw [sum_ite_mem univ A (fun _ => (-2)*walsh e A (e y)),
    univ_inter,sum_const,nsmul_eq_mul]
  ring

theorem walsh_law (K : Chain S) {p : ℝ}
    (hf : ∀ x i, K.P (e x) (e (toggle i x)) = p)
    (hr : ∀ x y, y ≠ x → (∀ i, y ≠ toggle i x) → K.P (e x) (e y) = 0)
    (z : S) (t : ℕ) :
    (Fintype.card S:ℝ) * ∑ x, law K z t x ^ 2 =
      ∑ A ∈ (univ : Finset (Fin k)).powerset, ((1-2*p*A.card)^t)^2 := by
  rw [← walsh_parseval e]
  apply sum_congr rfl
  intro A _
  rw [eigen_moment K z _ _ (walsh_step e K hf hr A),mul_pow,walsh_sq,mul_one]
end Q8.Cube
