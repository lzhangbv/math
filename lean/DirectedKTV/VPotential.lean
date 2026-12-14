import DirectedKTV.FBase

/-! A weighted comparison with no multiplicity loss from repeated visits.
Assign the full energy of each ordered transition to its lower endpoint.
Take the nondecreasing upper envelope of the resulting discounted potential. -/
noncomputable section
namespace Q8.Rev
open Finset DirectedMix
open scoped Classical
variable {S : Type} [Fintype S]

theorem transfer_abs (X Y : S) (a : S → S → ℝ) (ha : ∀ x y, 0 ≤ a x y)
    (L : ℝ) (hl : 0 < L)
    (test : ∀ g : S → ℝ, (∀ x y, 0 < a x y → |g x - g y| ≤ (a x y)⁻¹) →
      g X - g Y ≤ L) (f : S → ℝ) :
    diff f X Y ≤ L * ∑ x, ∑ y, a x y * diff f x y := by
  let E := ∑ x, ∑ y, a x y * diff f x y
  have nn : 0 ≤ E := sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (ha _ _) (sq_nonneg _)
  have inequality (c : ℝ) : c * (f X - f Y) ≤ L + c^2/4 * E := by
    let u := fun x => c * f x
    let q := fun x y => a x y * diff f x y
    have qn : ∀ x y, 0 ≤ q x y := fun x y => mul_nonneg (ha _ _) (sq_nonneg _)
    let b := fun y => ∑ x, if u y < u x then q x y + q y x else 0
    have bn (y) : 0 ≤ b y := sum_nonneg fun x _ =>
      ite_nonneg (add_nonneg (qn _ _) (qn _ _)) le_rfl
    have b_le : ∑ y, b y ≤ E := by
      let r := fun x y => if u y < u x then q x y else 0
      let s := fun x y => if u x < u y then q x y else 0
      have hb (x y) : (if u y < u x then q x y + q y x else 0) = r x y + s y x := by
        unfold r s; split <;> simp
      simp only [b,hb,sum_add_distrib]
      rw [sum_comm (f:=fun y x => r x y),←sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [←sum_add_distrib]
      apply sum_le_sum
      intro y _
      change r x y + s x y ≤ q x y
      unfold r s
      rcases lt_trichotomy (u x) (u y) with h|h|h
      · simp [h,not_lt.mpr h.le]
      · simpa [h] using qn x y
      · simp [h,not_lt.mpr h.le]
    let B := fun z => ∑ y ∈ univ.filter (fun y => u y < u z), b y
    have bound (z) : B z ≤ E := by
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => bn y).trans b_le
    have jump (y z) (hy : u y < u z) : B y + b y ≤ B z := by
      have sub : insert y (univ.filter fun i => u i < u y) ⊆
          univ.filter fun i => u i < u z := by
        refine insert_subset (by simp [hy]) ?_
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 hy⟩
      have h := sum_le_sum_of_subset_of_nonneg (f:=b) sub (fun i _ _ => bn i)
      rw [sum_insert (by simp),add_comm] at h
      exact h
    let disc := fun z => u z - c^2/4 * B z
    have mx (x : S) : ∃ z, u z ≤ u x ∧ ∀ w, u w ≤ u x → disc w ≤ disc z := by
      obtain ⟨z,hz,hi⟩ := exists_max_image (univ.filter fun z => u z ≤ u x)
        disc ⟨x,by simp⟩
      exact ⟨z,(mem_filter.mp hz).2,fun w hw => hi w (mem_filter.mpr ⟨mem_univ _,hw⟩)⟩
    choose z hz using mx
    have step_aux (x y : S) (d : ℝ) (hp : 0 < d)
        (pay : u y < u x → d * diff f x y ≤ b y) : disc (z x) - disc (z y) ≤ d⁻¹ := by
      rcases le_or_gt (u (z x)) (u y) with ht|ht
      · exact (sub_nonpos.mpr ((hz y).2 _ ht)).trans (by positivity)
      have drop : u x - u y ≤ d⁻¹ + c^2/4 * (d * diff f x y) := by
        apply le_of_mul_le_mul_left _ hp
        unfold u diff
        rw [mul_add,mul_inv_cancel₀ hp.ne']
        nlinarith only [sq_nonneg (d * c * (f x - f y) - 2)]
      have res := pay (ht.trans_le (hz x).1)
      have hit := mul_le_mul_of_nonneg_left
        (show B y + d * diff f x y ≤ B (z x) by linarith only [jump _ _ ht,res])
        (show 0 ≤ c^2/4 by positivity)
      have large := (hz y).2 y le_rfl
      unfold disc at large ⊢
      linarith only [(hz x).1,drop,hit,large]
    have one (x y : S) (h : u y < u x) : q x y + q y x ≤ b y := by
      apply le_trans _ (single_le_sum
        (f:=fun i => if u y < u i then q i y + q y i else 0)
        (fun i _ => ite_nonneg (add_nonneg (qn _ _) (qn _ _)) le_rfl) (mem_univ x))
      simp [h]
    have step (x y : S) (hp : 0 < a x y) : |disc (z x) - disc (z y)| ≤ (a x y)⁻¹ := by
      rw [abs_le, neg_le]
      constructor
      · rw [neg_sub]
        apply step_aux _ _ _ hp
        intro h
        rw [show diff f y x = diff f x y by unfold diff; ring]
        exact (le_add_of_nonneg_left (qn y x)).trans (one y x h)
      apply step_aux _ _ _ hp
      intro h
      exact (le_add_of_nonneg_right (qn y x)).trans (one x y h)
    have reach := test (fun x => disc (z x)) step
    have left := (hz X).2 X le_rfl
    have right : 0 ≤ c^2/4 * B (z Y) := mul_nonneg (by positivity) (sum_nonneg fun i _ => bn i)
    have hE := mul_le_mul_of_nonneg_left (bound X) (show 0 ≤ c^2/4 by positivity)
    unfold disc at reach left
    rw [mul_sub]
    change u X - u Y ≤ _
    linarith only [reach,left,right,hE,(hz Y).1]
  change (f X - f Y)^2 ≤ L * E
  by_cases he : f X - f Y = 0
  · rw [he,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have aux := inequality (2 * L / (f X - f Y))
  rw [div_mul_cancel₀ _ he] at aux
  field_simp at aux
  have fin := (le_div_iff₀ (sq_pos_of_ne_zero he)).mp aux
  linarith only [fin]
end Q8.Rev
