import Bourgain.Restoration

/-! Comparing a coarse row label with the incidence data in that row.
The upper bound charges each label according to its own number of refinements. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law
variable {Ω X Y L C : Type} [Fintype Ω] (P : Law Ω) (d : Ω → X → Y)
  (s : Finset X) (t : Ω → L)

theorem row_lower (h : ∀ x y, y ∈ atom d s x → t y = t x) :
    P.labelEntropy t ≤ P.H d s := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (neg_le_neg ?_) (P.pos x).le
  apply Real.log_le_log (P.mass_pos d s x)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (P.pos _).le)
  exact fun y hy => mem_filter.mpr ⟨mem_univ y,h x y hy⟩

def refinements (t : Ω → L) (code : Ω → C) (l : L) :=
  (univ.filter fun x => t x = l).image code

theorem refinement_count (code : Ω → C)
    (h : ∀ x y, t y = t x → code y = code x → y ∈ atom d s x) (l : L) :
    ∑ x ∈ univ.filter (fun x => t x = l), P.p x / P.mass d s x ≤
      (refinements t code l).card := by
  let T := univ.filter (fun x => t x = l)
  let J := refinements t code l
  have hm : ∀ x ∈ T, code x ∈ J := fun x hx => mem_image_of_mem code hx
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ _ ∈ J, (1 : ℝ) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      have hsub : T.filter (fun x => code x = code u) ⊆ atom d s u := by
        intro x hx
        obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
        apply h u x _ hx2
        exact (mem_filter.mp hx1).2.trans (mem_filter.mp hu).2.symm
      calc
        _ ≤ ∑ x ∈ atom d s u, P.p x / P.mass d s x :=
          sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            div_nonneg (P.pos x).le (P.mass_pos d s x).le
        _ = ∑ x ∈ atom d s u, P.p x / P.mass d s u :=
          sum_congr rfl fun _ hx => by rw [P.mass_eq d hx]
        _ = 1 := by rw [← sum_div]; exact div_self (P.mass_pos d s u).ne'
    _ = _ := by simp [J]

theorem row_upper (code : Ω → C) (tax : L → ℝ)
    (h : ∀ x y, t y = t x → code y = code x → y ∈ atom d s x)
    (hb : ∀ l, ((refinements t code l).card : ℝ) ≤ Real.exp (tax l)) :
    P.H d s ≤ P.labelEntropy t + ∑ x, P.p x * tax (t x) := by
  let b (x : Ω) := P.labelMass t (t x) * (P.p x / P.mass d s x) / Real.exp (tax (t x))
  have hp (x : Ω) : 0 < b x := div_pos
    (mul_pos (P.label_pos t x) (div_pos (P.pos x) (P.mass_pos d s x))) (Real.exp_pos _)
  have hs : ∑ x, b x ≤ 1 := by
    calc
      _ = ∑ x, ∑ y, if t x = t y then
          P.p y * (P.p x / P.mass d s x) / Real.exp (tax (t y)) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_filter]
        have he : univ.filter (fun y => t x = t y) = univ.filter (fun y => t y = t x) := by
          ext; simp [eq_comm]
        rw [he]
        unfold b labelMass
        rw [Finset.sum_mul, sum_div]
        exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
      _ ≤ _ := by
        rw [sum_comm, ← P.total]
        refine sum_le_sum fun y _ => ?_
        rw [← sum_filter, ← sum_div, ← Finset.mul_sum, div_le_iff₀ (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left ((P.refinement_count d s t code h _).trans (hb _))
          (P.pos y).le
  have he : P.avgLog b = -P.labelEntropy t - P.entropy + P.H d s -
      ∑ x, P.p x * tax (t x) := by
    unfold avgLog labelEntropy entropy H
    rw [← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold b
    have hq := div_pos (P.pos x) (P.mass_pos d s x)
    rw [Real.log_div (mul_pos (P.label_pos t x) hq).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_mul (P.label_pos t x).ne' hq.ne',
      Real.log_div (P.pos x).ne' (P.mass_pos d s x).ne']
    ring
  linarith [P.log_comparison b hp hs]

end Bourgain.Law
