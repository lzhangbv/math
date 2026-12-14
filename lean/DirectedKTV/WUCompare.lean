import DirectedKTV.WUCount
import DirectedKTV.WUWalk
import DirectedKTV.VPotential
import DirectedKTV.UEnd

/-! The unnormalized undirected comparison and the printed transition
kernel. We give both the coefficient from counting and the coefficient
rounded up in the manuscript. -/
noncomputable section
namespace Undir.Rev
open Q8.Repair DirectedMix Finset
open Q8.Weighted (deg mult)
open scoped Classical
variable {n : ℕ} {d : Margin n}

theorem tiny (d : Margin n) (hn : n ≤ 1) : Subsingleton (State d) := by
  constructor
  intro x y
  apply Subtype.ext
  funext i j
  have : i = j := by apply Fin.ext; omega
  subst j
  rw [x.property.diag,y.property.diag]

private theorem nn (t : Lift.Index d) (x y : State d) : 0 ≤ bill t x y :=
  sum_nonneg fun _ _ => by unfold mult; positivity

private theorem pos {r c : Margin n} (t : Q8.Incidence.Index r c) {i j : Fin n}
    (h : Q8.Incidence.H t.fst i j = true) : 0 < deg t i := by
  let v : Q8.Incidence.V n := .inl i
  let a : Q8.Incidence.D (Q8.Incidence.H t.fst) v := ⟨j,h⟩
  let b : Q8.Incidence.D (Q8.Incidence.H t.fst) v :=
    ⟨Q8.Incidence.atCell t v j,Q8.Incidence.atCell_mem t v j h⟩
  have ba : b ≠ a := fun e => Q8.Incidence.atCell_opp t v j h
    (congrArg (Q8.Incidence.bit t.fst.1.val v) (congrArg Subtype.val e))
  have : 1 < Fintype.card (Q8.Incidence.D (Q8.Incidence.H t.fst) v) :=
    Fintype.one_lt_card_iff.mpr ⟨b,a,ba⟩
  change 0 < Fintype.card (Q8.Incidence.D (Q8.Incidence.H t.fst) v) / 2
  omega

theorem estimate (t : Lift.Index d) (f : State d → ℝ) :
    diff f t.fst.1 t.fst.2 ≤ (n:ℝ)^2 * ∑ x, ∑ y, bill t x y * diff f x y := by
  by_cases np : 0 < n
  · apply Q8.Rev.transfer_abs _ _ _ (nn t) _ (by positivity)
    intro g test
    apply route t g
    intro x y k hk ht
    have copy := ht
    obtain ⟨_,_,_,_,_,hp,_,_⟩ := copy
    have u := pos _ hp.ha
    have v := pos _ hp.hb
    have pm : 0 < mult (Lift.full t) k.box := by unfold mult; positivity
    have sub : mult (Lift.full t) k.box ≤ bill t x y := by
      exact single_le_sum (f:=fun q : Key n => mult (Lift.full t) q.box)
        (fun i _ => by unfold mult; positivity) (mem_filter.mpr ⟨hk,ht⟩)
    apply (test x y (pm.trans_le sub)).trans
    simpa only [one_div] using one_div_le_one_div_of_le pm sub
  have := tiny d (by omega)
  rw [Subsingleton.elim t.fst.1 t.fst.2,show (n:ℝ) = 0 from by exact_mod_cast (show n = 0 from by omega)]
  simp [diff]

theorem comparison_tight (f : State d → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ (Fintype.card (State d):ℝ) * (10000*(n:ℝ)^5) *
      ∑ x, ∑ y, if Switch x y then diff f x y else 0 := by
  let N := (Fintype.card (State d):ℝ)
  let L := (n:ℝ)^2
  let D := 10000*(n:ℝ)^3
  calc
    _ = ∑ t : Lift.Index d, Lift.wt t * diff f t.fst.1 t.fst.2 := (Lift.demand f).symm
    _ ≤ ∑ t : Lift.Index d, Lift.wt t * (L * ∑ x, ∑ y, bill t x y * diff f x y) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (estimate i f) (Lift.wt_nn _)
    _ = L * ∑ x, ∑ y, total x y * diff f x y := by
      unfold total
      simp_rw [sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ L * (N * D * ∑ x, ∑ y, if Switch x y then diff f x y else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold L; positivity)
      simp_rw [mul_sum]
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      have h := mul_le_mul_of_nonneg_right (capacity x y) (show 0 ≤ diff f x y from sq_nonneg _)
      by_cases hs : Switch x y <;> simpa only [N,D,hs,ite_true,ite_false,mul_one,mul_zero,zero_mul] using h
    _ = _ := by unfold L D N; ring

theorem comparison (f : State d → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ (Fintype.card (State d):ℝ) * (40000*(n:ℝ)^5) *
      ∑ x, ∑ y, if Switch x y then diff f x y else 0 := by
  apply (comparison_tight f).trans
  apply mul_le_mul_of_nonneg_right
  · gcongr
    norm_num
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

theorem pi (d : Margin n) : PI (printed d) (40000 * (n:ℝ)^9) := by
  intro f hf
  by_cases h : Nonempty (State d)
  · have hp : 0 < (Fintype.card (State d):ℝ) := by positivity
    have bound := comparison f
    rw [sum_diff f hf] at bound
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = 2 * (Fintype.card (State d):ℝ) * norm2 f := by ring
      _ ≤ _ := bound
      _ ≤ (Fintype.card (State d):ℝ) * (40000*(n:ℝ)^5) *
          ((n:ℝ)^4 * energy (printed d) f) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold energy
        simp_rw [mul_sum]
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        rw [←mul_assoc]
        split
        next hs => exact le_mul_of_one_le_left (sq_nonneg _) (BoxTags.printed_budget hs)
        exact mul_nonneg (mul_nonneg (by positivity) ((printed d).nn _ _)) (sq_nonneg _)
      _ = _ := by ring
  · have := not_nonempty_iff.mp h
    simp [norm2,energy]

end Undir.Rev
