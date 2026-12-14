import DirectedKTV.TwoSided
import DirectedKTV.LoopErasure
/-!
A model-independent local-record criterion. Witnesses need only exist for
the links permitted by the square construction. They can include edges
that are never actually used. No spectral or flow bound is assumed.
-/
noncomputable section
namespace TwoSided
open DirectedMix Finset
open scoped Classical
variable {S I : Type} [Fintype S] [Fintype I]

/-- All transitions under consideration, including unused alternatives. -/
def support (W : S → S → Prop) :=
  univ.filter fun e : S × S => W e.1 e.2

theorem estimate {W : S → S → Prop} {x y : S} {l : ℕ} (h : Trail W l x y)
    {L : ℝ} (le : (l:ℝ) ≤ L) (f : S → ℝ) :
    diff f x y ≤ L * ∑ e ∈ support W, diff f e.1 e.2 := by
  obtain ⟨p,m,hx,hy,hm,ok⟩ := h
  obtain ⟨q,k,h0,hk,kl,sub,inj⟩ := erase_loops p m
  have inc : edges q k ⊆ support W := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub _ he)
    exact mem_filter.mpr ⟨mem_univ _,ok _ (mem_range.mp hi)⟩
  have bd : (k:ℝ) ≤ L := le_trans (by exact_mod_cast kl.trans hm) le
  have hh := sum_mul_sq_le_sq_mul_sq (range k)
    (fun _ => (1:ℝ)) (fun i => f (q i) - f (q (i+1)))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [sum_range_sub' (fun i => f (q i)),h0,hk,hx,hy] at hh
  have hsum : (∑ e ∈ edges q k, diff f e.1 e.2) ≤ ∑ e ∈ support W, diff f e.1 e.2 :=
    sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => sq_nonneg _
  rw [edges,sum_image inj] at hsum
  exact hh.trans (mul_le_mul bd hsum (sum_nonneg fun _ _ => sq_nonneg _)
    ((Nat.cast_nonneg k).trans bd))

/-- A cover by frames. Each frame has room for at most C total weight.
In applications C counts companion states and the small binary payload.
The size of the outer menu can exploit the observed endpoints. -/
def Framed {F : Type} [DecidableEq F] (w : I → ℝ) (use : I → Prop)
    (tag : F → I → Prop) (menu : Finset F) (C : ℝ) : Prop :=
  (∀ i, use i → ∃ b ∈ menu, tag b i) ∧
  ∀ b ∈ menu, ∀ s : Finset I, (∀ i ∈ s, tag b i) → (∑ i ∈ s, w i) ≤ C

theorem bound {F : Type} [DecidableEq F] {w : I → ℝ} {use : I → Prop}
    {tag : F → I → Prop} {menu : Finset F} {C : ℝ}
    (h : Framed w use tag menu C) (nn : ∀ i, 0 ≤ w i) :
    (∑ i with use i, w i) ≤ (menu.card:ℝ) * C := by
  calc
    _ ≤ ∑ i, ∑ b ∈ menu, if tag b i then w i else 0 := by
      rw [sum_filter]
      apply sum_le_sum
      intro i _
      split
      next hi =>
        obtain ⟨b,hb,m⟩ := h.1 i hi
        exact (ite_eq_left m : (if tag b i then w i else (0:ℝ)) = w i).symm.le.trans
          (single_le_sum (f:=fun b => if tag b i then w i else 0)
            (fun _ _ => by split; apply nn; exact le_rfl) hb)
      exact sum_nonneg fun b _ => by split; apply nn; exact le_rfl
    _ ≤ ∑ _ ∈ menu, C := by
      rw [sum_comm]
      apply sum_le_sum
      intro b hb
      rw [← sum_filter]
      exact h.2 b hb _ fun _ hi => (mem_filter.mp hi).2
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- Local repair trails and a finite encoding per frame imply a Poincaré
inequality. The witnesses, frame type and rates may vary by transition. -/
theorem poincare (K : Chain S) (w : I → ℝ) (X Y : I → S) (W : I → S → S → Prop)
    (nn : ∀ i, 0 ≤ w i)
    (mass : ∀ f : S → ℝ, ∑ i, w i * diff f (X i) (Y i) = ∑ x, ∑ y, diff f x y)
    (l : ℕ) (L D : ℝ) (le : (l:ℝ) ≤ L)
    (trails : ∀ i, Trail (W i) l (X i) (Y i))
    (frames : ∀ x y, (∃ i, W i x y) → ∃ (F : Type) (menu : Finset F)
       (tag : F → I → Prop) (C : ℝ), Framed w (fun i => W i x y) tag menu C ∧
          (menu.card:ℝ) * C ≤ Fintype.card S * D * K.P x y)
    (hd : 0 ≤ D) : PI K (L * D) := by
  have hl := (Nat.cast_nonneg l).trans le
  have cap (x y : S) :
      (∑ i with W i x y, w i) ≤ Fintype.card S * D * K.P x y := by
    by_cases h : ∃ i, W i x y
    · obtain ⟨_,_,_,_,cover,sz⟩ := frames _ _ h
      exact (bound cover nn).trans sz
    have ne : ∀ i, ¬W i x y := not_exists.mp h
    simp only [ne,filter_false,sum_empty]
    exact mul_nonneg (mul_nonneg (by positivity) hd) (K.nn x y)
  intro f hf
  by_cases h : Nonempty S
  · have hp : (0:ℝ) < Fintype.card S := by positivity
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ i, w i * diff f (X i) (Y i) := by rw [mass,sum_diff f hf]; ring
      _ ≤ ∑ i, w i * (L * ∑ e ∈ support (W i), diff f e.1 e.2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (estimate (trails i) le f) (nn i)
      _ = L * ∑ e : S × S, (∑ i with W i e.1 e.2, w i) * diff f e.1 e.2 := by
        unfold support
        simp_rw [sum_mul,sum_filter]
        rw [sum_comm (γ:=S × S),mul_sum]
        apply sum_congr rfl
        intro i _
        rw [mul_left_comm, mul_sum]
        simp
      _ ≤ L * (Fintype.card S * D * energy K f) := by
        apply mul_le_mul_of_nonneg_left _ hl
        rw [Fintype.sum_prod_type]
        unfold energy
        simp only [mul_sum]
        exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
          rw [← mul_assoc _ (K.P _ _) _]
          exact mul_le_mul_of_nonneg_right (cap _ _) (sq_nonneg _)
      _ = _ := by ring
  · have := not_nonempty_iff.mp h
    simp [norm2,energy]
end TwoSided
