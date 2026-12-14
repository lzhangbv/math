import DirectedKTV.Walk
import DirectedKTV.Cut
import DirectedKTV.Flips
import DirectedKTV.Polynomial

/-!
# Rapid mixing of the loopless directed switch chain

The state space is the subtype of all binary n by n matrices satisfying
the two prescribed margins and the forbidden diagonal. No stability,
routing, expansion, or nondegeneracy assumption on the margins is used.
-/
noncomputable section
namespace Q8
open Q8.Repair Q8.Kernel Q8.Incidence Q8.Coding DirectedMix
variable {n : ℕ} {r c : Margin n}

theorem record_exists (t : Index r c) (e : Endpts r c) (h : Walk.OnEdge t e) :
    ∃ a, Valid a e.1 t := by
  obtain ⟨D,ho,_,_,_,L,d,F,g,B,W,eq,hg,hr,_,hz⟩ := h
  have hw := (Bridge.bounds hg).1
  obtain ⟨s,hs,hop⟩ := Flips.flips t ho.plan ho.linked eq hw
  obtain ⟨k,hk⟩ := exists_cut ho eq hw
  let Z := d.grid (Assemble.state t.fst.1.val L) g.1
  let a : Data r c :=
    ⟨⟨W,hr.partner⟩,Z,companion t.fst.1.val t.fst.2.val Z,s,k⟩
  refine ⟨a,⟨rfl,ho.plan.prefix_compatible eq hw,hz,hr.mask,hs,?_,hk⟩⟩
  intro v i hi
  cases v <;> exact hop _ i hi

def routing (r c : Margin n) : Routes (chain r c) (n^2) (Index r c) :=
  Walk.route record_exists

theorem traffic (r c : Margin n) (e : Endpts r c) :
    (routing r c).load e ≤ (Fintype.card (State r c):ℝ) * (((n^2 : ℕ):ℝ)+1)^17 :=
  (routing r c).traffic e

theorem poincare (r c : Margin n) : PI (chain r c) (Routes.C (n^2)) :=
  (routing r c).poincare

theorem rapid_mixing (hn : 3 ≤ n) (z : State r c) {ε : ℝ} (he : 0 < ε) (t : ℕ)
    (ht : (6 * (n:ℝ)^8 * ((n:ℝ)^2+1)^17) *
      (Real.log (Fintype.card (State r c)) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    tv (chain r c) z t ≤ ε := by
  apply (routing r c).tv_bound (by nlinarith) he z t
  unfold Routes.C
  rw [Nat.cast_pow,← pow_mul]
  exact ht

/-- Explicit uniform bound at accuracy 1/4 for every prescribed degree sequence. -/
theorem quarter_mixing (hn : 3 ≤ n) (z : State r c) (t : ℕ)
    (ht : 786432 * n^44 ≤ t) :
    (∑ x, |law (chain r c) z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  apply (routing r c).tv_bound (by nlinarith) (by norm_num : (0:ℝ) < 1/4)
  rw [show (1:ℝ) / (1/4) = 4 by norm_num]
  exact (Polynomial.threshold r c hn).trans (by exact_mod_cast ht)
end Q8
