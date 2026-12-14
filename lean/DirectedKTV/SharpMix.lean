import DirectedKTV.SharpLoad
/-! The directed chain of Section 6. The constants below are uniform in
    the active shores and include rejection and all empty branches. -/
noncomputable section
namespace Q8.Sharp
open Repair Kernel Incidence DirectedMix Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

theorem demand (f : State r c → ℝ) :
    ∑ t : Index r c, wt t * diff f t.fst.1 t.fst.2 =
    ∑ x, ∑ y, diff f x y := by
  rw [← sum_fiberwise univ (fun t : Index r c => t.fst)]
  trans ∑ z : Endpts r c, diff f z.1 z.2
  · apply sum_congr rfl
    intro z _
    let u : Index r c := ⟨z,somePsi z⟩
    have hp : (0:ℝ) < den u := by exact_mod_cast den_pos u
    trans ∑ _ ∈ univ.filter (fun t : Index r c => t.fst = z), (1 / (den u:ℝ)) * diff f z.1 z.2
    · apply sum_congr rfl
      intro t ht
      unfold wt den
      rw [(mem_filter.mp ht).2]
    · rw [sum_const,Incidence.multiplicity,nsmul_eq_mul]
      change (den u:ℝ) * _ = _
      field_simp
  · exact Fintype.sum_prod_type _

theorem cost (F : Flow r c) (t : Index r c) (f : State r c → ℝ) :
    diff f t.fst.1 t.fst.2 ≤ (3/4*(n:ℝ)^4) * ∑ e ∈ F.used t, diff f e.1 e.2 := by
  unfold Flow.used edges
  rw [sum_image (F.ok t).simple]
  have hh := sum_mul_sq_le_sq_mul_sq (range (F.len t))
    (fun _ => (1:ℝ)) (fun i => f (F.p t i) - f (F.p t (i+1)))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [sum_range_sub' (fun i => f (F.p t i))] at hh
  obtain ⟨a,b⟩ := Prod.mk.inj (F.ok t).ends
  rw [a,b] at hh
  have le : 4 * (F.len t:ℝ) ≤ 3*(n:ℝ)^4 := by
    have h := (F.ok t).length
    exact_mod_cast (show 4*F.len t ≤ 3*n^4 by omega)
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith)
    (sum_nonneg fun i _ => sq_nonneg _))

theorem accounting (F : Flow r c) (f : State r c → ℝ) :
    ∑ t, wt t * (∑ e ∈ F.used t, diff f e.1 e.2) =
      ∑ e : Endpts r c, F.load e * diff f e.1 e.2 := by
  unfold Flow.load
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm (γ := Endpts r c)]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,mul_sum]

theorem charge (hn : 3 ≤ n) (F : Flow r c) (f : State r c → ℝ) :
    ∑ e : Endpts r c, F.load e * diff f e.1 e.2 ≤
      (Fintype.card (State r c) : ℝ) * (49152*(n:ℝ)^8) * energy (Reduced.chain r c) f := by
  rw [Fintype.sum_prod_type]
  unfold energy
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
    rw [← mul_assoc _ ((Reduced.chain r c).P _ _) _]
    exact mul_le_mul_of_nonneg_right (load_bound hn F (x,y)) (sq_nonneg _)

theorem poincare (hn : 3 ≤ n) (r c : Margin n) :
    PI (Reduced.chain r c) (36864*(n:ℝ)^12) := by
  let F := flow r c
  intro f hf
  by_cases h : Nonempty (State r c)
  · have hp : (0:ℝ) < Fintype.card (State r c) := by positivity
    apply le_of_mul_le_mul_left _ hp
    calc
      _ = ∑ t : Index r c, wt t * diff f t.fst.1 t.fst.2 := by
        rw [demand, sum_diff f hf];ring
      _ ≤ ∑ t, wt t * (3/4*(n:ℝ)^4 * ∑ e ∈ F.used t, diff f e.1 e.2) :=
          sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (cost F t f) (by unfold wt; positivity)
      _ = 3/4*(n:ℝ)^4 * ∑ e : Endpts r c, F.load e * diff f e.1 e.2 := by
          rw [← accounting, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          apply (mul_le_mul_of_nonneg_left (charge hn F f) (show 0 ≤ 3/4*(n:ℝ)^4 by positivity)).trans
          exact le_of_eq (by ring)
  · have := not_nonempty_iff.mp h
    simp [norm2,energy]

theorem accuracy (hn : 3 ≤ n) (z : State r c) {ε : ℝ} (he : 0 < ε) (t : ℕ)
    (ht : 36864*(n:ℝ)^12 *
      (Real.log (Fintype.card (State r c)) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    (∑ x, |Reduced.process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ ε := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have big : 1 < 36864*(n:ℝ)^12 := by linarith [one_le_pow₀ h1 (n:=12)]
  rw [Reduced.process_eq]
  exact mixing _ big (poincare hn r c) he z t ht

theorem directed_mixing (z : State r c) (t : ℕ) (ht : 30720 * n^14 ≤ t) :
    (∑ x, |Reduced.process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  by_cases hn : 3 ≤ n
  · apply accuracy hn z (by norm_num : (0:ℝ) < 1/4) t
    rw [show (1:ℝ)/(1/4)=4 by norm_num]
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have h9 : (9:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have hlog : Real.log (Fintype.card (State r c)) / 2 + Real.log 4 ≤ 5/6*(n:ℝ)^2 := by
      linarith [Polynomial.log_card r c, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 36864*(n:ℝ)^12 by positivity)).trans
    rw [show 36864*(n:ℝ)^12 * (5/6*(n:ℝ)^2) = 30720*(n:ℝ)^14 by ring]
    exact_mod_cast ht
  rw [Reduced.process_eq]
  change tv (Reduced.chain r c) z t ≤ 1/4
  rw [Reduced.tiny_mixing (by omega)]
  norm_num

theorem proposed_bound (z : State r c) (t : ℕ) (ht : 31104 * n^14 ≤ t) :
    (∑ x, |Reduced.process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 :=
  directed_mixing z t (by omega)
end Q8.Sharp
