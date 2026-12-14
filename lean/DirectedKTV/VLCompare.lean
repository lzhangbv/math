import DirectedKTV.VLLoad
import DirectedKTV.VPotential

/-! Section 5 and the two-channel comparison in unnormalized sums. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Partition Sharp Moves DirectedMix Finset
open scoped Classical
variable {m : ℕ} {r c : Margin m} {t : Index r c}

private theorem mark_pos {i j : Fin m} (h : H t.fst i j = true) : 0 < Weighted.deg t i := by
  let v := (Sum.inl i : Incidence.V m)
  let a : D (H t.fst) v := ⟨j,h⟩
  let b : D (H t.fst) v := ⟨atCell t v j,atCell_mem t v j h⟩
  have ba : b ≠ a := fun e => atCell_opp t v j h (congrArg (bit t.fst.1.val v) (congrArg Subtype.val e))
  have : 1 < Fintype.card (D (H t.fst) v) := Fintype.one_lt_card_iff.mpr ⟨b,a,ba⟩
  change 0 < Fintype.card (D (H t.fst) v) / 2
  omega

theorem extend_lip (n : ℕ) (D : Decode r c) (hn : 0 < n) (t : Index r c)
    (g : State r c → ℝ)
    (test : ∀ U V, 0 < price n D t U V → |g U - g V| ≤ (price n D t U V)⁻¹) :
    ∃ G : Table m → ℝ, (∀ x : State r c, G x.val = g x) ∧ lip n D t G := by
  let G := fun A : Table m => if h : Exact r c A then g ⟨A,h⟩ else 0
  have ext (x : State r c) : G x.val = g x := by simp [G,x.property]
  have lipG : lip n D t G := by
    intro U V a h
    have u := mark_pos h.1.ha
    have v := mark_pos h.1.hb
    have pos : 0 < Weighted.mult t a.box := by unfold Weighted.mult; positivity
    have sub : Weighted.mult t a.box ≤ gross D t U V :=
      single_le_sum (f:=fun a : Key m => Weighted.mult t a.box) (fun i _ => by unfold Weighted.mult; positivity)
        (mem_filter.mpr ⟨mem_univ a,h⟩)
    have hk := kappa_pos hn U V
    have high : 0 < price n D t U V := div_pos (pos.trans_le sub) hk
    rw [ext,ext]
    apply (test U V high).trans
    change (gross D t U V / kappa n U V)⁻¹ ≤ kappa n U V * _
    rw [inv_div,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa only [one_div] using one_div_le_one_div_of_le pos sub
  exact ⟨G,ext,lipG⟩

theorem estimate (n : ℕ) (D : Decode r c) (hn : 0 < n)
    (route : ∀ (t : Index r c) (g : Table m → ℝ), lip n D t g →
      g t.fst.1.val - g t.fst.2.val ≤ 3*(n:ℝ)^2)
    (t : Index r c) (f : State r c → ℝ) :
    diff f t.fst.1 t.fst.2 ≤ 3*(n:ℝ)^2 * ∑ U, ∑ V, price n D t U V * diff f U V := by
  apply transfer_abs _ _ _ (price_nn n D t) _ (by positivity)
  intro g test
  obtain ⟨G,ext,lipG⟩ := extend_lip n D hn t g test
  simpa only [ext] using route t G lipG

def WeightedBound (n : ℕ) (D : Decode r c) (f : State r c → ℝ) : Prop :=
    (∑ u, ∑ v, diff f u v) ≤ ∑ t : Index r c, wt t *
      (3*(n:ℝ)^2 * ∑ U, ∑ V, price n D t U V * diff f U V)

theorem load_comparison (n : ℕ) (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (f : State r c → ℝ) (h : WeightedBound n D f) :
    (∑ u, ∑ v, diff f u v) ≤ (Fintype.card (State r c):ℝ) *
      (30000*(n:ℝ)^5 * (∑ u : State r c, ∑ v : State r c, if Switch u.val v.val then diff f u v else 0) +
       144*(n:ℝ)^3 * (∑ u : State r c, ∑ v : State r c, if Triangle u.val v.val then diff f u v else 0)) := by
  let L := 3*(n:ℝ)^2
  calc
    _ ≤ ∑ t : Index r c, wt t * (L * ∑ U, ∑ V, price n D t U V * diff f U V) := h
    _ = L * ∑ U, ∑ V, load n D U V * diff f U V := by
      unfold load
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro U _
      rw [sum_comm]
      apply sum_congr rfl
      intro V _
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ _ := by
      simp_rw [mul_sum,←sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro U _
      apply sum_le_sum
      intro V _
      unfold L
      have dn : 0 ≤ diff f U V := sq_nonneg _
      by_cases h : Switch U.val V.val
      · have ht : ¬Triangle U.val V.val := fun e => exclusive (A:=U) (B:=V) h e
        rw [ite_eq_left h,ite_eq_right ht]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (load4 D hn hr hc (U:=U) (V:=V) h) dn) (by positivity)).trans (le_of_eq (by ring))
      rw [ite_eq_right h]
      by_cases g : Triangle U.val V.val
      · rw [ite_eq_left g]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (load6 D hn hr hc (U:=U) (V:=V) g) dn) (by positivity)).trans (le_of_eq (by ring))
      rw [ite_eq_right g,load_zero n D h g]
      simp

theorem compare_strong (n : ℕ) (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (route : ∀ (t : Index r c) (g : Table m → ℝ), lip n D t g →
      g t.fst.1.val - g t.fst.2.val ≤ 3*(n:ℝ)^2)
    (f : State r c → ℝ) :
    (∑ u, ∑ v, diff f u v) ≤ (Fintype.card (State r c):ℝ) *
      (30000*(n:ℝ)^5 * (∑ u : State r c, ∑ v : State r c, if Switch u.val v.val then diff f u v else 0) +
       144*(n:ℝ)^3 * (∑ u : State r c, ∑ v : State r c, if Triangle u.val v.val then diff f u v else 0)) := by
  apply load_comparison n D hn hr hc f
  unfold WeightedBound
  rw [← demand f]
  exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
    (estimate n D hn route t f) (by unfold wt; positivity)

theorem round_comparison (n : ℕ) (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (f : State r c → ℝ) (bound : WeightedBound n D f) :
    (∑ u, ∑ v, diff f u v) ≤ (Fintype.card (State r c):ℝ) *
      (40000*(n:ℝ)^5 * (∑ u : State r c, ∑ v : State r c, if Switch u.val v.val then diff f u v else 0) +
       192*(n:ℝ)^3 * (∑ u : State r c, ∑ v : State r c, if Triangle u.val v.val then diff f u v else 0)) := by
  apply (load_comparison n D hn hr hc f bound).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add <;> apply mul_le_mul_of_nonneg_right
  · gcongr; norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
  · gcongr; norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem comparison (n : ℕ) (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (route : ∀ (t : Index r c) (g : Table m → ℝ), lip n D t g →
      g t.fst.1.val - g t.fst.2.val ≤ 3*(n:ℝ)^2)
    (f : State r c → ℝ) :
    (∑ u, ∑ v, diff f u v) ≤ (Fintype.card (State r c):ℝ) *
      (40000*(n:ℝ)^5 * (∑ u : State r c, ∑ v : State r c, if Switch u.val v.val then diff f u v else 0) +
       192*(n:ℝ)^3 * (∑ u : State r c, ∑ v : State r c, if Triangle u.val v.val then diff f u v else 0)) := by
  apply (compare_strong n D hn hr hc route f).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add <;> apply mul_le_mul_of_nonneg_right
  · gcongr; norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
  · gcongr; norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl
end Q8.Rev
