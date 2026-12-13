import Bourgain.Scale

noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {k n : ℕ}

theorem large_threshold (hk : 3 ≤ k) (h : EnergyBound (k-1)) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n, 1 ≤ n → ∀ a : Circle n → ℝ, a ∈ evenUnit n →
      M^(2*k) < energy k point a →
      2^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a ≤ ε := by
  obtain ⟨L,hL,h⟩ := h
  let D := 2^(k+k) * (1 + L^(2*(k-1)))^2
  let M := max 1 (D/ε)
  have hm : 1 ≤ M := le_max_left _ _
  refine ⟨M,hm,fun n hn a ha hbig => ?_⟩
  have hM := zero_lt_one.trans_le hm
  have hp := lt_trans (pow_pos hM _) hbig
  have hv := h (Circle n) n point (point_circle hn) a ha.1
  rw [ha.2.2, one_pow, mul_one] at hv
  have h0 : 0 ≤ energy (k-1) point a := by
    rw [energy_zero_sum _ a ha.2.1]
    exact sum_nonneg fun _ _ => zeroWeight_nonneg _ ha.1 _
  rw [div_le_iff₀ hp,mul_comm ε,← div_le_iff₀ he]
  calc
    _ ≤ D / ε := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hv) 2) (by positivity)) he.le
    _ ≤ M := le_max_right _ _
    _ ≤ M^(2*k) := le_self_pow₀ hm (by omega)
    _ ≤ _ := hbig.le

theorem window (hk : 3 ≤ k) (h : EnergyBound (k-1)) :
    ∃ c C δ M : ℝ, 0 < c ∧ c < C ∧ 1 ≤ C ∧ 0 < δ ∧ 1 ≤ M ∧
      ∀ n, 1 ≤ n → ∀ a : Circle n → ℝ, ∀ ha : Extremal k a,
      M^(2*k) < energy k point a → ∀ hp : 0 < energy k point a,
      ∃ (H : ℝ) (o : Circle n), 1 ≤ H ∧
        δ ≤ (momentLaw k ha.1 hp).prob (univ.filter fun x => localized c C H o x.val) := by
  let m := ((k+k : ℕ) : ℝ)
  have hm : 6 ≤ m := by unfold m;exact_mod_cast (show 6 ≤ k+k by omega)
  have hm' : 0 < m := by linarith
  let α := 1 / (4*(m-2))
  have ht : 0 < 4*(m-2) := by linarith
  have hα : 0 < α := by unfold α; positivity
  have h1 : α ≤ 1 := (div_le_iff₀ ht).mpr (by linarith)
  have hsmall : 4*(m-2)*α ≤ 1 := by unfold α; rw [mul_one_div,div_self ht.ne']
  let c := min (α/16) (Real.log 2/2)
  have hc := min_le_left (α/16) (Real.log 2/2)
  have hc0 : 0 < c := lt_min (by positivity) (half_pos (Real.log_pos (by norm_num)))
  let ε := α / (256*m)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε ≤ α/32 := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
  have he' : m*ε = α / 256 := by unfold ε; field_simp
  obtain ⟨M,hM,hbig⟩ := large_threshold hk h hε
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (5:ℝ)/8 < 1)
  let C := stretch (k+k)^j
  have hC : 1 ≤ C := one_le_pow₀ (show 1 ≤ stretch (k+k) by
    unfold stretch;linarith [Nat.cast_nonneg (α := ℝ) (k+k)])
  refine ⟨c,C,α/16,M,hc0,lt_of_lt_of_le (hc.trans_lt (by linarith)) hC,hC,by positivity,hM,?_⟩
  intro n hn a ha hmom hp
  obtain ⟨H,o,hH,ho,ho'⟩ := choose_scale ha.1 hα
  have herr := hbig n hn a ha.1 hmom
  have hi := (ha.outside_iterate hk hn hp (show radius (point o) = n from o.property) hH
    hsmall ho herr (by linarith) j).2
  refine ⟨H,o,hH,localized_mass hk hn ha hp hH hα h1 hc0.le hc (min_le_right _ _) ho' o
    (herr.trans he) ?_⟩
  refine (mul_le_mul_of_nonneg_left hi hm'.le).trans ?_
  have h2 : (5/8:ℝ)^j*α ≤ ε := (mul_le_of_le_one_right (by positivity) h1).trans hj.le
  linarith [mul_le_mul_of_nonneg_left h2 hm'.le]

end Bourgain
