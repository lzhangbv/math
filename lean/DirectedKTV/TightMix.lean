import DirectedKTV.TightFlow
import DirectedKTV.BipSupport
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace Q8.Tight
open Repair Kernel DirectedMix Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

theorem accuracy (hn : 3 ≤ n) (K : Chain (State r c)) (hc : Rates K)
    (z : State r c) {ε : ℝ} (he : 0 < ε) (t : ℕ)
    (ht : 4608*(n:ℝ)^10*((n:ℝ)-1)^2 *
      (Real.log (Fintype.card (State r c)) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    tv K z t ≤ ε := by
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ) := by linarith
  have h2 : 1 ≤ (n:ℝ)-1 := by linarith
  have big : 1 < 4608*(n:ℝ)^10*((n:ℝ)-1)^2 := by
    have p := mul_le_mul (one_le_pow₀ h1 (n:=10)) (one_le_pow₀ h2 (n:=2)) zero_le_one (by positivity)
    linarith only [p]
  exact mixing _ big (pi K hc) he z t ht

theorem log_bound (hn : 3 ≤ n) (z : State r c) :
    4608*(n:ℝ)^10*((n:ℝ)-1)^2 *
      (Real.log (Fintype.card (State r c)) / 2 + Real.log 4) ≤ 1598*(n:ℝ)^14 := by
  have : Nonempty (State r c) := ⟨z⟩
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hc : Real.log (Fintype.card (State r c)) ≤ (n:ℝ)^2 * Real.log 2 := by
    have hp : (0:ℝ) < Fintype.card (State r c) := by positivity
    apply (Real.log_le_log hp (show _ ≤ (2:ℝ)^(n^2) by exact_mod_cast Polynomial.state_card r c)).trans
    rw [Real.log_pow,Nat.cast_pow]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  have ht : ((n:ℝ)-1)^2 * ((n:ℝ)^2+4) ≤ (n:ℝ)^4 := by
    have h : 0 ≤ (2*(n:ℝ)-5)*(n:ℝ)^2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith only [h,h3]
  have hd : 2304*Real.log 2 ≤ 1598 := by linarith only [Real.log_two_lt_d9]
  calc
    _ ≤ 4608*(n:ℝ)^10*((n:ℝ)-1)^2 * (((n:ℝ)^2+4)*Real.log 2/2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc,h4]) (by positivity)
    _ = (2304 * Real.log 2)*(n:ℝ)^10 * (((n:ℝ)-1)^2 * ((n:ℝ)^2+4)) := by ring
    _ ≤ 1598 * (n:ℝ)^10 * (n:ℝ)^4 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hd (by positivity)) ht (by positivity) (by positivity)
    _ = _ := by ring

theorem quarter (K : Chain (State r c)) (hc : 3 ≤ n → Rates K)
    (z : State r c) (t : ℕ) (ht : 1598*n^14 ≤ t) : tv K z t ≤ 1/4 := by
  by_cases hn : 3 ≤ n
  · apply accuracy hn K (hc hn) z (by norm_num : (0:ℝ) < 1/4) t
    rw [show (1:ℝ)/(1/4)=4 by norm_num]
    exact (log_bound hn z).trans (by exact_mod_cast ht)
  have h (x : State r c) := tiny (by omega : n < 3) x z
  have card := Fintype.card_eq_one_iff.mpr ⟨z,h⟩
  have one (x : State r c) : law K z t x = 1 := by
    have hs := law_sum K z t
    rw [sum_eq_single x (fun y _ hy => (hy ((h y).trans (h x).symm)).elim) (by simp)] at hs
    exact hs
  simp [tv,center,one,card]

theorem directed_mixing (z : State r c) (t : ℕ) (ht : 1598*n^14 ≤ t) :
    (∑ x, |Reduced.process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  rw [Reduced.process_eq]
  exact quarter (Reduced.chain r c)
    (fun hn => ⟨fun _ _ => Sharp.cap_two hn, fun _ _ => Sharp.cap_three hn⟩) z t ht

theorem bipartite_mixing (s : Bip.Shores r c) (z : State r c) (t : ℕ)
    (ht : 1598*n^14 ≤ t) :
    (∑ x, |Bip.process s z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  rw [Bip.process_eq]
  exact quarter (Bip.chain s)
    (fun _ => ⟨fun _ _ => Bip.lower s, fun _ _ h => (Bip.no_triangle s h).elim⟩) z t ht
end Q8.Tight
