import DirectedKTV.VLCompare
import DirectedKTV.VLNormalize
import DirectedKTV.VLConclusion
import DirectedKTV.VBBip

/-! The rates of the two kernels against the two channels of the comparison.
Switches and chordless six-cycle flips are mutually exclusive.
All other proposals can only increase the energy. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Moves DirectedMix Finset
open scoped Classical

variable {m n : ℕ} {r c : Margin m} {K : Chain (State r c)}

def Comparison (n : ℕ) (r c : Margin m) : Prop :=
  ∀ f : State r c → ℝ, (∑ u, ∑ v, diff f u v) ≤ (Fintype.card (State r c):ℝ) *
    (40000*(n:ℝ)^5 * (∑ u : State r c, ∑ v : State r c, if Switch u.val v.val then diff f u v else 0) +
     192*(n:ℝ)^3 * (∑ u : State r c, ∑ v : State r c, if Triangle u.val v.val then diff f u v else 0))

theorem Comparison.normalized (cmp : Comparison n r c) (f : State r c → ℝ) :
    variance f ≤
      40000*(n:ℝ)^5 * dirichlet (fun U V => Switch U.val V.val) f +
      192*(n:ℝ)^3 * dirichlet (fun U V => Triangle U.val V.val) f :=
  normalize (A:=fun U V : State r c => Switch U.val V.val)
    (B:=fun U V : State r c => Triangle U.val V.val) (n:=n) f (cmp f)

theorem Comparison.pi (cmp : Comparison n r c)
    (sw : ∀ U V, Switch U.val V.val → 1 ≤ (n:ℝ)^4*K.P U V)
    (tr : ∀ U V, Triangle U.val V.val → 1 ≤ (n:ℝ)^6*K.P U V) :
    PI K (40000*(n:ℝ)^9) := by
  intro f hf
  by_cases hs : Nonempty (State r c)
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card (State r c))
    have h := cmp f
    rw [sum_diff f hf] at h
    rw [show (Fintype.card (State r c):ℝ) * (2 * norm2 f) =
        2 * Fintype.card (State r c) * norm2 f by ring]
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold energy
    simp_rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro U _
    apply sum_le_sum
    intro V _
    have dn : 0 ≤ diff f U V := sq_nonneg _
    have kp := K.nn U V
    by_cases h4 : Switch U.val V.val
    · have h6 : ¬ Triangle U.val V.val := fun h6 => exclusive (A:=U) (B:=V) h4 h6
      rw [ite_eq_left h4,ite_eq_right h6]
      apply (le_mul_of_one_le_right (by positivity) (sw U V h4)).trans
      exact le_of_eq (by ring)
    rw [ite_eq_right h4]
    by_cases h6 : Triangle U.val V.val
    · rw [ite_eq_left h6]
      apply (le_mul_of_one_le_right (by positivity) (tr U V h6)).trans
      linarith only [show 0 ≤ (n:ℝ)^9 * K.P U V * diff f U V by positivity]
    rw [ite_eq_right h6,mul_zero,mul_zero,add_zero]
    positivity
  have _ := not_nonempty_iff.mp hs
  simp [norm2,energy]

theorem directed_pi (r c : Margin n) (cmp : Comparison n r c) :
    PI (Reduced.chain r c) (40000*(n:ℝ)^9) := by
  apply cmp.pi
  · intro U V h
    by_cases hn : 3 ≤ n
    · exact Sharp.cap_two hn h
    exact (h.ne (congrArg Subtype.val (Q8.tiny (by omega) U V))).elim
  · intro U V h
    by_cases hn : 3 ≤ n
    · have u := Sharp.cap_three (r:=r) (c:=c) hn (U:=U) (V:=V) h
      linarith only [u]
    exact (h.ne (congrArg Subtype.val (Q8.tiny (by omega) U V))).elim

theorem bip_pi (s : Bip.Shores r c) (cmp : Comparison (Bip.size s) r c) :
    PI (Bip.chain s) (40000*(Bip.size s:ℝ)^9) :=
  cmp.pi (fun _ _ h => Bip.rate s h) (fun U V h => (Bip.no_triangle s (A:=U) (B:=V) h).elim)

theorem directed_conclusion (r c : Margin n) (cmp : Comparison n r c) :
    Conclusion n (Reduced.chain r c) :=
  conclusion (directed_pi r c cmp) (Polynomial.log_card _ _) fun _ => ⟨Q8.tiny (by omega)⟩

theorem bip_conclusion (s : Bip.Shores r c) (cmp : Comparison (Bip.size s) r c) :
    Conclusion (Bip.size s) (Bip.chain s) :=
  conclusion (bip_pi s cmp) (Bip.log_count s) (Bip.tiny s)
end Q8.Rev
