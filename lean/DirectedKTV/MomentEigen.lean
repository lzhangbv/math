import DirectedKTV.MomentBase

/-! The magnetization and its centered square are eigenfunctions. -/
noncomputable section
namespace Q8.Cube
open Finset DirectedMix
variable {k : ℕ} {S : Type} [Fintype S]
variable (K : Chain S) (e : (Fin k → Bool) ≃ S) {p : ℝ}
variable (hf : ∀ x i, K.P (e x) (e (toggle i x)) = p)
variable (hr : ∀ x y, y ≠ x → (∀ i, y ≠ toggle i x) → K.P (e x) (e y) = 0)

include hf hr in
theorem step_cube (f : S → ℝ) (x : Fin k → Bool) :
    step K f (e x) = f (e x) + p * (∑ i, (f (e (toggle i x)) - f (e x))) := by
  classical
  let g := fun y => K.P (e x) (e y) * (f (e y) - f (e x))
  let h := fun i => toggle i x
  have su : (∑ y, g y) = ∑ y ∈ univ.image h, g y := by
    symm
    apply sum_subset (subset_univ _)
    intro y _ hy
    by_cases he : y = x
    · simp [g,he]
    have ho : ∀ i, y ≠ toggle i x :=
      fun i hi => hy (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩)
    simp [g,hr x y he ho]
  rw [sum_image (toggle_injective x).injOn] at su
  change (∑ y, K.P (e x) (e y) * (f (e y) - f (e x))) =
    ∑ i, K.P (e x) (e (toggle i x)) * (f (e (toggle i x)) - f (e x)) at su
  simp_rw [hf] at su
  rw [← mul_sum] at su
  have su' : (∑ y, K.P (e x) y * (f y - f (e x))) =
      p * ∑ i, (f (e (toggle i x)) - f (e x)) := by
    rw [← e.sum_comp]; exact su
  rw [← su']
  simp only [step, mul_sub, sum_sub_distrib, ← sum_mul, K.row, one_mul]
  ring

def spin (b : Bool) : ℝ := if b then -1 else 1

def mag (s : S) : ℝ := ∑ j, spin (e.symm s j)

omit [Fintype S] in
theorem mag_eq (x : Fin k → Bool) : mag e (e x) = ∑ j, spin (x j) := by
  simp [mag]

omit [Fintype S] in
theorem mag_pos_corner : mag e (e (fun _ => false)) = (k : ℝ) := by
  simp [mag_eq,spin]

theorem spin_sq (b : Bool) : (spin b)^2 = 1 := by
  cases b <;> norm_num [spin]

omit [Fintype S] in
theorem mag_toggle (x : Fin k → Bool) (i : Fin k) :
    mag e (e (toggle i x)) = mag e (e x) - 2 * spin (x i) := by
  have hm (j : Fin k) : spin (toggle i x j) =
      spin (x j) - (if j=i then 2 * spin (x i) else 0) := by
    by_cases h : j=i
    · subst j
      rw [toggle_self]
      cases hx : x i <;> norm_num [spin]
    · simp [toggle,h]
  rw [mag_eq,mag_eq]
  simp_rw [hm]
  simp [sum_sub_distrib]

include hf hr in
theorem step_mag (s : S) :
    step K (mag e) s = (1-2*p) * mag e s := by
  obtain ⟨x,rfl⟩ := e.surjective s
  rw [step_cube K e hf hr]
  have ht (i : Fin k) : mag e (e (toggle i x)) - mag e (e x) = (-2)*spin (x i) := by
    rw [mag_toggle]; ring
  simp_rw [ht]
  rw [← mul_sum,← mag_eq e x]; ring

include hf hr in
theorem step_mag_sq (s : S) :
    step K (fun y => mag e y ^ 2 - (k:ℝ)) s =
      (1-4*p) * (mag e s ^ 2 - (k:ℝ)) := by
  obtain ⟨x,rfl⟩ := e.surjective s
  rw [step_cube K e hf hr]
  have ht (i : Fin k) : (mag e (e (toggle i x)) ^ 2 - (k:ℝ)) -
      (mag e (e x) ^ 2 - (k:ℝ)) = 4 - (4*mag e (e x))*spin (x i) := by
    rw [mag_toggle,sub_sq,mul_pow,spin_sq]; ring
  simp_rw [ht]
  rw [sum_sub_distrib,← mul_sum,← mag_eq e x,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end Q8.Cube
