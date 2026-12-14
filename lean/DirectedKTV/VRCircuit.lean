import DirectedKTV.VRPrefix
import DirectedKTV.VSum

/-! The comparison via Lemma 2.2. Each term in the shifted Walsh sum
is bounded before summing over circuits. Nonnegativity lets us reuse
the total local energy. The sum of the length factors is at most 3n². -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Sharp Finset DirectedMix Partition Assemble
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {t : Index r c} {i : Fin (m^2)}
  {L D F : List (Arc m)} {d : Arc m}

theorem arcFee_nn (n : ℕ) (t : Index r c) (d : Arc m) : 0 ≤ arcFee n t d :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (toll_nn _ _ _ _ _ _) (toll_nn _ _ _ _ _ _)

theorem circuit_energy (hn : 0 < n) (o : Ordered t D) (hd : d ∈ D)
    (hi : i ∈ activeKeys t) (lab : labels t i d) (f : State r c → ℝ) :
    diff f (shifted i t).fst.1 (flip (shifted i t) i) ≤
      arcFee n t d * ∑ U, ∑ V, price n decoder t U V * diff f U V := by
  obtain ⟨L,F,eq⟩ := List.mem_iff_append.mp hd
  obtain ⟨hx,hy⟩ := shifted_segment o eq hi lab
  apply transfer_nn _ _ _ (price_nn n decoder t) _ (arcFee_nn _ _ _)
  intro g test
  obtain ⟨G,ext,lipG⟩ := extend_lip n decoder hn t g test
  rw [←ext,←ext,hx,hy]
  exact (one_arc o eq (hx ▸ (shifted i t).fst.1.property) lipG).2

theorem sum_circuits (hn : 0 < n) (hr : (Reduced.active r).card ≤ n)
    (t : Index r c) (f : State r c → ℝ) :
    (∑ i ∈ activeKeys t, diff f (shifted i t).fst.1 (flip (shifted i t) i)) ≤
      3*(n:ℝ)^2 * ∑ U, ∑ V, price n decoder t U V * diff f U V := by
  obtain ⟨D,o⟩ := ordered_exists t (orbit_arc t)
  let E := ∑ U, ∑ V, price n decoder t U V * diff f U V
  have en : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (price_nn _ _ _ _ _) (sq_nonneg _)
  have sub (i j) (h : H t.fst i j = true) : i ∈ Reduced.active r := by
    by_contra ha
    exact (diff_iff _ _ _ |>.mp h)
      ((Reduced.inactive_rows t.fst.1 _ ha _).trans (Reduced.inactive_rows t.fst.2 _ ha _).symm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (budget n o (Reduced.active r) sub hr) en)
  have dist (B : List (Arc m)) :
      (B.map (arcFee n t)).sum * E = (B.map (fun d => arcFee n t d * E)).sum := by
    induction B with
    | nil => simp
    | cons a B ih => simp [add_mul,ih]
  rw [dist]
  apply sum_into_list (labels t)
  · exact fun d _ => mul_nonneg (arcFee_nn n t d) en
  · intro i hi
    obtain ⟨d,hd,_,lab⟩ := active_is_circuit o hi
    exact ⟨d,hd,lab,circuit_energy hn o hd hi lab f⟩
  intro i hi j _ d _ p q
  obtain ⟨x,hx⟩ := labels_mem p hi
  exact ((p x).mp hx).symm.trans ((q x).mp hx)

theorem circuit_bound (hn : 0 < n) (hr : (Reduced.active r).card ≤ n)
    (f : State r c → ℝ) : WeightedBound n decoder f :=
  (shifted_cube f).trans (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (sum_circuits hn hr t f) (by unfold wt; positivity))

theorem walsh_comparison (hr : (Reduced.active r).card ≤ n)
    (hc : (Reduced.active c).card ≤ n) : Comparison n r c := by
  by_cases hn : 0 < n
  · exact fun f => round_comparison n decoder hn hr hc f (circuit_bound hn hr f)
  have eq (U V : State r c) : U=V := by
    apply Subtype.ext
    funext i j
    have hi : i ∉ Reduced.active r := by
      intro hi
      have := card_pos.mpr (show (Reduced.active r).Nonempty from ⟨i,hi⟩)
      omega
    rw [Reduced.inactive_rows U i hi,Reduced.inactive_rows V i hi]
  intro f
  have dz (U V) : DirectedMix.diff f U V = 0 := by simp [DirectedMix.diff,eq U V]
  simp [dz]
end Q8.Rev
