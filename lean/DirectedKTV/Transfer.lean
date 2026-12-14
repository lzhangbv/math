import DirectedKTV.Result

/- The same paths may be used with a different symmetric lazy chain.
   No condition is placed on the extra moves of that chain. -/
noncomputable section
namespace DirectedMix.Routes
open Finset
variable {S R : Type} [Fintype S] [DecidableEq S] [Fintype R]
  {K : Chain S} {M : ℕ} (A : Routes K M R)
  (J : Chain S) (B0 : ℝ) (hB : 0 ≤ B0)
  (hc : ∀ r e, e ∈ A.useEdge r → 1 ≤ B0 * J.P e.1 e.2)
include A hB hc
theorem reweight (f : S → ℝ) :
    ∑ e : S × S, A.load e * diff f e.1 e.2 ≤
    ((Fintype.card S : ℝ) * ((M:ℝ)+1)^17) * B0 * energy J f := by
  let B := (Fintype.card S : ℝ) * ((M:ℝ)+1)^17
  have hl (e : S × S) : A.load e ≤ B * B0 * J.P e.1 e.2 := by
    have bn : 0 ≤ B := by unfold B; positivity
    by_cases h : ∃ r, e ∈ A.useEdge r
    · obtain ⟨r,hr⟩ := h
      rw [mul_assoc]
      exact (A.traffic e).trans (le_mul_of_one_le_right bn (hc r e hr))
    · push Not at h
      have hz : A.load e = 0 := by simp [load,h]
      rw [hz]; exact mul_nonneg (by positivity) (J.nn _ _)
  rw [Fintype.sum_prod_type]
  unfold energy
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
    rw [← mul_assoc _ (J.P _ _) _]
    exact mul_le_mul_of_nonneg_right (hl (x,y)) (sq_nonneg _)


theorem compare : PI J (3*(M:ℝ)^2 * B0 * ((M:ℝ)+1)^17) := by
  intro f hf
  by_cases h : Nonempty S
  · have hn : (0:ℝ) < Fintype.card S := by positivity
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = ∑ r, A.wt r * diff f (A.demand r).1 (A.demand r).2 := by
        rw [A.demand_sum, sum_diff f hf];ring
      _ ≤ ∑ r, A.wt r * (3*(M:ℝ)^2 * ∑ e ∈ A.useEdge r, diff f e.1 e.2) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (A.route_cost r f) (A.weight_nn r)
      _ = 3*(M:ℝ)^2 * ∑ e : S × S, A.load e * diff f e.1 e.2 := by
          rw [← A.accounting, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          apply (mul_le_mul_of_nonneg_left (reweight A J B0 hB hc f) (show 0 ≤ 3*(M:ℝ)^2 by positivity)).trans
          exact le_of_eq (by ring)
  · have := not_nonempty_iff.mp h
    simp [norm2,energy]

end DirectedMix.Routes

namespace Q8
open Q8.Repair Q8.Kernel Q8.Moves DirectedMix
variable {n : ℕ} {r c : Margin n}

/-- The lower bounds required of an alternative proposal kernel. -/
def Rates (J : Chain (State r c)) : Prop :=
  (∀ x y : State r c, Switch x.val y.val → 1 ≤ 24*(n:ℝ)^6 * J.P x y) ∧
  (∀ x y : State r c, Triangle x.val y.val → 1 ≤ 24*(n:ℝ)^6 * J.P x y)

theorem alternate_pi (hn : 3 ≤ n) (J : Chain (State r c)) (hr : Rates J) :
    PI J (72*(n:ℝ)^10*((n:ℝ)^2+1)^17) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hc : ∀ t e, e ∈ (routing r c).useEdge t → 1 ≤ 24*(n:ℝ)^6 * J.P e.1 e.2 := by
    intro t e h
    by_cases eq : e.1 = e.2
    · rw [eq]
      have h6 := one_le_pow₀ hn1 (n:=6)
      exact (J.hold _).trans (mul_le_mul_of_nonneg_right (by linarith) (J.nn _ _))
    have hl : Legal e.1.val e.2.val := by
      by_contra hh
      have hh' := (routing r c).cap t e h
      rw [no_other_rate eq hh,mul_zero] at hh'
      norm_num at hh'
    exact hl.elim (hr.1 _ _) (hr.2 _ _)
  have ht := (routing r c).compare J (24*(n:ℝ)^6) (by positivity) hc
  rw [Nat.cast_pow,show 3*((n:ℝ)^2)^2 * (24*(n:ℝ)^6) = 72*(n:ℝ)^10 by ring] at ht
  exact ht

theorem alternate_quarter (hn : 3 ≤ n) (J : Chain (State r c)) (hr : Rates J)
    (z : State r c) (t : ℕ) (ht : 9437184 * n^46 ≤ t) : tv J z t ≤ 1/4 := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hb : 1 < 72*(n:ℝ)^10*((n:ℝ)^2+1)^17 := by
    have h := one_le_pow₀ hn1 (n:=10)
    apply lt_of_lt_of_le (show 1 < 72*(n:ℝ)^10 by linarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by nlinarith))
  apply mixing J hb (alternate_pi hn J hr) (by norm_num : (0:ℝ)<1/4) z t
  rw [show (1:ℝ) / (1/4) = 4 by norm_num]
  have h := mul_le_mul_of_nonneg_left (Polynomial.threshold r c hn)
    (show (0:ℝ) ≤ 12*(n:ℝ)^2 by positivity)
  rw [Routes.C,Nat.cast_pow,← mul_assoc,
    show 12*(n:ℝ)^2*(6*((n:ℝ)^2)^4*((n:ℝ)^2+1)^17) = 72*(n:ℝ)^10*((n:ℝ)^2+1)^17 by ring,
    show 12*(n:ℝ)^2*(786432*(n:ℝ)^44) = 9437184*(n:ℝ)^46 by ring] at h
  exact h.trans (by exact_mod_cast ht)
end Q8
