import DirectedKTV.MomentWalsh

/-! Section 2. An unnormalised Walsh proof of the sign-cube inequality.
Unused signs are allowed. They contribute zero to the single-flip sum. -/
noncomputable section
namespace Q8.Rev
open Finset DirectedMix Cube
open scoped Classical
variable {k : ℕ}
abbrev Signs (k : ℕ) := Fin k → Bool

def negSigns (x : Signs k) : Signs k := fun i => !(x i)
def oneSign (i : Fin k) : Signs k := fun j => decide (j=i)

private theorem sign_inv : Function.Involutive (negSigns (k:=k)) :=
  fun x => by ext; simp [negSigns]

private theorem neg_walsh (A : Finset (Fin k)) (x : Signs k) :
    walsh (Equiv.refl _) A (negSigns x) = (-1:ℝ)^A.card * walsh (Equiv.refl _) A x := by
  have h (i : Fin k) : spin (negSigns x i) = (-1:ℝ)*spin (x i) := by
    unfold negSigns; cases x i <;> norm_num [spin]
  simp only [walsh,Equiv.refl_symm,Equiv.refl_apply,h,prod_mul_distrib,prod_const]

private theorem coefficient (g : Signs k → ℝ) (A : Finset (Fin k)) :
    (∑ x, (g x - g (negSigns x)) * walsh (Equiv.refl _) A x)^2 ≤
    ∑ i : Fin k, (∑ x, (g x - g (toggle i x)) * walsh (Equiv.refl _) A x)^2 := by
  let c := ∑ x, g x * walsh (Equiv.refl _) A x
  have first : ∑ x, g (negSigns x) * walsh (Equiv.refl _) A x = (-1:ℝ)^A.card * c := by
    let e : Signs k ≃ Signs k := ⟨negSigns, negSigns,sign_inv,sign_inv⟩
    rw [←e.sum_comp (fun x => g (negSigns x) * walsh (Equiv.refl _) A x)]
    unfold c
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    change g (negSigns (negSigns x)) * walsh (Equiv.refl _) A (negSigns x) = _
    rw [sign_inv x,neg_walsh];ring
  simp only [sub_mul,sum_sub_distrib,first]
  by_cases h : A.Nonempty
  · obtain ⟨i,hi⟩ := h
    apply le_trans _ (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i))
    have hi' : ∑ x, g (toggle i x) * walsh (Equiv.refl _) A x = -c := by
      have invol : Function.Involutive (toggle i) := by
        intro x;funext j;by_cases e : j=i <;> simp [toggle,e]
      let e : Signs k ≃ Signs k := ⟨toggle i,toggle i,invol,invol⟩
      rw [←e.sum_comp (fun x => g (toggle i x) * walsh (Equiv.refl _) A x)]
      unfold c
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      change g (toggle i (toggle i x)) * walsh (Equiv.refl _) A (toggle i x) = _
      have m := walsh_toggle (Equiv.refl _) A x i
      simp only [Equiv.refl_apply,ite_eq_left hi] at m
      rw [invol x]; linarith only [congrArg (fun a : ℝ => g x * a) m]
    rw [hi']
    have hsq : ((-1:ℝ)^A.card)^2 = 1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    change (c - (-1:ℝ)^A.card*c)^2 ≤ (c - -c)^2
    rcases sq_eq_one_iff.mp hsq with e|e <;> rw [e] <;> nlinarith [sq_nonneg c]
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,pow_zero,one_mul]
  unfold c;rw [not_nonempty_iff_eq_empty.mp h,sub_self,zero_pow (by decide : 2 ≠ (0:ℕ))];positivity

theorem walsh_antipodal (g : Signs k → ℝ) :
    ∑ x, diff g x (negSigns x) ≤ ∑ x, ∑ i : Fin k, diff g x (toggle i x) := by
  have h := sum_le_sum (s:=(univ : Finset (Fin k)).powerset) fun A _ => coefficient g A
  rw [walsh_parseval (Equiv.refl _) (fun x => g x - g (negSigns x)),sum_comm (s:=(univ : Finset (Fin k)).powerset)] at h
  simp_rw [show ∀ i : Fin k,
      (∑ A ∈ (univ : Finset (Fin k)).powerset,
        (∑ x, (g x - g (toggle i x))*walsh (Equiv.refl _) A x)^2) =
      (Fintype.card (Signs k):ℝ)*(∑ x, (g x - g (toggle i x))^2) from
      fun i => walsh_parseval (Equiv.refl _) _] at h
  rw [←mul_sum] at h
  rw [sum_comm]
  exact le_of_mul_le_mul_left h (by positivity)

/-- The average over signs can be removed by the measure-preserving action
of recolouring all circuits whose selected sign is true. -/
theorem weighted_cube {S : Type} [Fintype S] (w : S → ℝ) (hw : ∀ x,0 ≤ w x)
    (flip : Signs k → S → S) (inv : ∀ p, Function.Involutive (flip p))
    (same : ∀ p t, w (flip p t) = w t) (g : S → ℝ)
    (neg : ∀ p t, g (flip (negSigns p) t) = g (flip (fun _ => true) (flip p t)))
    (step : ∀ p t i, g (flip (toggle i p) t) = g (flip (oneSign i) (flip p t))) :
    (∑ t, w t * diff g t (flip (fun _ => true) t)) ≤
      ∑ t, w t * ∑ i : Fin k, diff g t (flip (oneSign i) t) := by
  let A (t : S) := w t * diff g t (flip (fun _ => true) t)
  let B (t : S) := w t * ∑ i : Fin k, diff g t (flip (oneSign i) t)
  have close (t : S) : ∑ p, A (flip p t) ≤ ∑ p, B (flip p t) := by
    have h := mul_le_mul_of_nonneg_left (walsh_antipodal fun p => g (flip p t)) (hw t)
    simpa only [diff,neg,step,A,B,same,mul_sum] using h
  have reduce (C : S → ℝ) : (∑ t, ∑ p, C (flip p t)) =
      (Fintype.card (Signs k):ℝ)* ∑ t, C t := by
    rw [sum_comm]
    have key (p) : ∑ t, C (flip p t) = ∑ t, C t :=
      (show S ≃ S from ⟨flip p,flip p,inv p,inv p⟩).sum_comp _
    simp only [key,sum_const,card_univ,nsmul_eq_mul]
  have h := sum_le_sum (s:=univ) fun t _ => close t
  rw [reduce A,reduce B] at h
  exact le_of_mul_le_mul_left h (by positivity)
end Q8.Rev
