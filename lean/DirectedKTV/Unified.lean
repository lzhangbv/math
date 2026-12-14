import DirectedKTV.UnifiedKernel

/-!
# Unconditional mixing for the directed kernel of Section 6

The only inputs to 'directed_mixing' are a realization, a time and its
integer lower bound. The two transition-rate hypotheses of the comparison
theorem are discharged here using the actual proposal experiment.
-/
noncomputable section
namespace Q8.Unified
open Q8.Repair Q8.Kernel Q8.Moves DirectedMix Finset
variable {n k : ℕ} {r c : Margin n}

/-- Uniform sampling of tickets chooses the two k-subsets uniformly and
independently. Every pair of subsets has exactly the same fibre size. -/
theorem choices_per_pair (s t : Pick n k) :
    (univ.filter fun p : Ticket n k => p.fst = (s,t)).card =
    Fintype.card (Pair (Fin k) (Fin k)) := by
  rw [fibre_card]
  exact pair_count s t

/-- Forward evolution for the two equiprobable uniform branches. -/
def process (z : State r c) : ℕ → State r c → ℝ
  | 0 => fun x => if x = z then 1 else 0
  | t+1 => fun y => ∑ x, process z t x * (mass 2 x y + mass 3 x y)

theorem process_eq (z : State r c) (t : ℕ) :
    process z t = law (chain r c) z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [process,ih,law_forward]
    rfl

theorem rates (hn : 3 ≤ n) (r c : Margin n) : Rates (chain r c) :=
  published_rates hn _ (fun _ _ h => (switch_rate h).ge)
    (fun _ _ h => (triangle_rate h).ge)

theorem poincare (hn : 3 ≤ n) (r c : Margin n) :
    PI (chain r c) (72*(n:ℝ)^10*((n:ℝ)^2+1)^17) :=
  alternate_pi hn _ (rates hn r c)

theorem rapid_mixing (hn : 3 ≤ n) (z : State r c) {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (ht : (72*(n:ℝ)^10*((n:ℝ)^2+1)^17) *
      (Real.log (Fintype.card (State r c)) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    (∑ x, |process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ ε := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hb : 1 < 72*(n:ℝ)^10*((n:ℝ)^2+1)^17 := by
    have h := one_le_pow₀ hn1 (n:=10)
    apply lt_of_lt_of_le (show 1 < 72*(n:ℝ)^10 by linarith)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by nlinarith))
  rw [process_eq]
  exact mixing _ hb (poincare hn r c) hε z t ht

theorem tiny_mixing (hn : n < 3) (z : State r c) (t : ℕ) :
    tv (chain r c) z t = 0 := by
  have hc := Fintype.card_eq_one_iff.mpr ⟨z,fun y => tiny hn y z⟩
  have e (x : State r c) : law (chain r c) z t x = 1 := by
    have hs := law_sum (chain r c) z t
    rw [sum_eq_single x (fun a _ ha => (ha (tiny hn a x)).elim) (by simp)] at hs
    exact hs
  simp [tv,center,e,hc]

/-- This includes the singleton spaces when k-subsets are unavailable. -/
theorem directed_mixing (z : State r c) (t : ℕ) (ht : 9437184 * n^46 ≤ t) :
    (∑ x, |process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  rw [process_eq]
  change tv (chain r c) z t ≤ 1/4
  by_cases h : 3 ≤ n
  · exact unified_quarter h _ (fun _ _ hs => (switch_rate hs).ge)
      (fun _ _ hs => (triangle_rate hs).ge) z t ht
  · rw [tiny_mixing (by omega)]
    norm_num
end Q8.Unified
