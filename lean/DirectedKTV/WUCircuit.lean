import DirectedKTV.WUClosed

/-! Single-circuit derivation of the comparison for undirected graphs.
The Walsh sum charges the first of the two lifted arcs of each active
key. Its two marked incidence factors are paid once in the arc fee. -/
noncomputable section
namespace Undir.SignCube
open Q8 Q8.Orbit Q8.Incidence Q8.Rev Q8.Partition Q8.Assemble DirectedMix Finset
open Q8.Repair (Margin)
open Q8.Weighted (fw bw mass mass_le)
open Undir.Rev (bill total capacity)
open private Undir.Rev.nn from DirectedKTV.WUCompare
open scoped Classical
variable {n : ℕ} {d : Margin n} {t : Lift.Index d} {D : List (Arc n)}

theorem fee_nonneg (t : Lift.Index d) (a : Arc n) : 0 ≤ fee t a := by
  unfold fee fw bw Q8.Weighted.cost; positivity

theorem total_fee (o : Ordered (Lift.full t) D) (f : State d → ℝ) :
    (D.map (fun a => fee t a * work t f)).sum ≤ (n:ℝ)^2 * work t f := by
  let T := Lift.full t
  have nn (u : Arc n) : 0 ≤ fw T u + bw T u := by
    unfold fw bw Q8.Weighted.cost
    positivity
  have nonneg (F : List (Arc n)) : 0 ≤ mass T F := List.sum_nonneg (by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact nn _)
  have agg (F : List (Arc n)) : (F.map (fee t)).sum ≤ (mass T F)^2 := by
    induction F with
    | nil => simp [mass]
    | cons a F ih =>
      have add : mass T (a::F) = (fw T a + bw T a) + mass T F := by simp [mass]
      rw [add,List.map_cons,List.sum_cons]
      change 4 * (fw T a * bw T a) + _ ≤ _
      nlinarith only [ih,sq_nonneg (fw T a-bw T a),mul_nonneg (nn a) (nonneg F)]
  have eq (F : List (Arc n)) :
      (F.map (fun a => fee t a * work t f)).sum = (F.map (fee t)).sum * work t f := by
    induction F with
    | nil => simp
    | cons a F ih => simp only [List.map_cons,List.sum_cons,add_mul,ih]
  rw [eq]
  apply mul_le_mul_of_nonneg_right ((agg D).trans (pow_le_pow_left₀ (nonneg D) (mass_le o) 2))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Undir.Rev.nn _ _ _) (sq_nonneg _)

theorem estimate (t : Lift.Index d) (f : State d → ℝ) :
    (∑ i ∈ activeKeys t, segment f t i) ≤ (n:ℝ)^2 * ∑ x, ∑ y, bill t x y * diff f x y := by
  obtain ⟨D,o⟩ := ordered_exists (Lift.full t) (orbit_arc _)
  apply le_trans _ (total_fee o f)
  apply sum_into_list (fun i a => ∃ x : Cell n, a.used x.1 x.2 ∧ label t x = i)
  · intro a _
    apply mul_nonneg (fee_nonneg t a)
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Undir.Rev.nn _ _ _) (sq_nonneg _)
  · intro i hi
    obtain ⟨a,ha,x,hx,ki,mn⟩ := active_first o hi
    obtain ⟨L,F,eq⟩ := List.mem_iff_append.mp ha
    exact ⟨a,ha,⟨x,hx,ki⟩,segment_bound f o eq hx ki mn⟩
  rintro i _ j _ a ha ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ((on_arc o ha hx y).mpr (.inl hy)).symm

theorem comparison_tight (f : State d → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ (Fintype.card (State d):ℝ) * (10000*(n:ℝ)^5) *
      ∑ x, ∑ y, if Switch x y then diff f x y else 0 := by
  let N := (Fintype.card (State d):ℝ)
  let L := (n:ℝ)^2
  let D := 10000*(n:ℝ)^3
  calc
    _ ≤ ∑ t : Lift.Index d, Lift.wt t * ∑ i ∈ activeKeys t, segment f t i := cube_prior f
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

end Undir.SignCube
