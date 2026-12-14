import DirectedKTV.VLSpectrum
/-! Exact point-mass L² prefactor and a common strictly positive power.
All distances are for the same transition law as the proposal kernels. -/
noncomputable section
namespace Q8.Rev
open DirectedMix Finset
open scoped Real
variable {S : Type} [Fintype S] [DecidableEq S]
private theorem initial_eq (K : Chain S) (z : S) : norm2 (center K z 0) = 1 - 1/(Fintype.card S : ℝ) := by
  have : Nonempty S := ⟨z⟩
  let a := 1/(Fintype.card S : ℝ)
  have hn : (Fintype.card S : ℝ) ≠ 0 := by positivity
  have h : norm2 (center K z 0) = 1 - a := by
    calc
      _ = ∑ x, ((if x = z then 1 - 2*a else 0) + a^2) := by
        apply sum_congr rfl
        intro x _
        change ((if x=z then (1:ℝ) else 0) - a)^2 = _
        split <;> ring
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true,
          sum_const, card_univ, nsmul_eq_mul]
        unfold a
        field_simp
        ring
  exact h

theorem density_norm (K : Chain S) {C : ℝ} (hC : 1 < C) (hp : PI K C)
    (z : S) (t : ℕ) :
    norm2 (center K z t) ≤ Real.exp (-(t : ℝ)/C)^2 * (1-1/(Fintype.card S:ℝ)) := by
  induction t with
  | zero => simp [initial_eq]
  | succ t ih =>
    have cp : 0 < C := by linarith
    have ha : 0 ≤ 1 - 1/C := by rw [sub_nonneg,div_le_iff₀ cp];linarith
    have hab : 1 - 1/C ≤ Real.exp (-1/C) := by rw [show 1 - 1/C = -1/C + 1 by ring]; exact Real.add_one_le_exp _
    rw [center_step]
    apply (contraction K hC hp _ (center_sum K z t)).trans
    rw [Nat.cast_succ, show -((t:ℝ)+1)/C = -1/C + -(t:ℝ)/C by ring, Real.exp_add, mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ ha hab _) ih (sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)

theorem tv_exp {C : ℝ} {K : Chain S} (hC : 1 < C) (hp : PI K C)
    (z : S) (t : ℕ) :
    tv K z t ≤ (1/2:ℝ) * √((Fintype.card S:ℝ)-1) * Real.exp (-(t:ℝ)/C) := by
  have _ : Nonempty S := ⟨z⟩
  have hn : 0 < (Fintype.card S : ℝ) := by positivity
  have h1 : 0 ≤ (Fintype.card S:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos)
  have c := sum_mul_sq_le_sq_mul_sq (univ : Finset S) (fun _ => (1:ℝ)) (fun i => |center K z t i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_univ, nsmul_eq_mul, mul_one] at c
  have d := c.trans (mul_le_mul_of_nonneg_left (density_norm K hC hp z t) hn.le)
  have h : (∑ i, |center K z t i|)^2 ≤
      (√((Fintype.card S:ℝ)-1) * Real.exp (-(t:ℝ)/C))^2 := by
    rw [mul_pow,Real.sq_sqrt h1]
    apply d.trans
    field_simp
    exact le_of_eq (by ring)
  have u := le_of_sq_le_sq h (by positivity)
  unfold tv
  linarith

def Irreducible (K : Chain S) := ∀ x y : S, ∃ t, 0 < law K x t y

theorem positive_power {K : Chain S} {C : ℝ} (hp : PI K C) (hC : 1 < C) :
    ∃ t, ∀ x y : S, 0 < law K x t y := by
  by_cases he : Nonempty S
  · let ε := 1 / (4 * (Fintype.card S:ℝ))
    have pos : 0 < ε := by unfold ε; positivity
    obtain ⟨t,ht⟩ := exists_nat_ge (C * (Real.log (Fintype.card S) / 2 + Real.log (1/ε)))
    refine ⟨t,fun x y => ?_⟩
    have h := mixing K hC hp pos x t ht
    have s := single_le_sum (s:=univ) (f:=fun i => |center K x t i|)
      (fun i _ => abs_nonneg _) (mem_univ y)
    have u := (neg_le_abs (center K x t y)).trans s
    have v : 1/(Fintype.card S:ℝ) = 4*ε := by unfold ε; ring
    unfold tv at h
    unfold center at u h
    linarith
  exact ⟨0,fun x => (he ⟨x⟩).elim⟩

theorem singleton_tv {K : Chain S} (h : Fintype.card S = 1) (x : S) (t : ℕ) :
    tv K x t = 0 := by
  have _ := Fintype.card_le_one_iff_subsingleton.mp h.le
  have hl := law_sum K x t
  rw [sum_eq_single x (fun y _ hy => (hy (Subsingleton.elim _ _)).elim) (fun g => (g (mem_univ _)).elim)] at hl
  rw [tv,sum_eq_single x (fun y _ hy => (hy (Subsingleton.elim _ _)).elim) (fun g => (g (mem_univ _)).elim)]
  simp [center,hl,h]
end Q8.Rev
