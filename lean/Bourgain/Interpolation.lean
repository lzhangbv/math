import Bourgain.Mixed
import Bourgain.Selection

/-! Parameters for all even moments, and the passage from endpoint moment
estimates on a single condition to Selection.SingleEstimate. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace Bourgain

theorem interpolation_parameters {k : ℕ} (hk : 3 ≤ k) :
    ∃ q : ℕ, Even q ∧ 2 ≤ q ∧ q ≤ k ∧ ∃ θ τ : ℝ, 0 < θ ∧ θ ≤ 1/2 ∧ 0 ≤ τ ∧
      2*θ + q*τ = 1 ∧ θ + τ + ((2*k-3 : ℕ) : ℝ) * ((2*k : ℕ) : ℝ)⁻¹ = 1 := by
  by_cases he : k = 3
  · subst k
    exact ⟨2,by decide,by decide,by decide,1/2,0,by norm_num⟩
  let q := 2 * (k/2)
  have h1 : 2 < q := by unfold q; omega
  have h2 : 2*k < 3*q := by unfold q; omega
  have h3 : (2 : ℝ) < q := by exact_mod_cast h1
  have h4 : (2 : ℝ)*k < 3*q := by exact_mod_cast h2
  have h5 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  let M := (2 : ℝ)*k
  have hm : 0 < M := by unfold M; positivity
  let d := M * ((q : ℝ)-2)
  have hd : 0 < d := mul_pos hm (by linarith)
  let θ := (3*q-M) / d
  let τ := (M-6) / d
  have ht : 0 < θ := div_pos (sub_pos.mpr h4) hd
  have hu : 0 ≤ τ := div_nonneg (by unfold M; linarith) hd.le
  have ha : 2*θ + q*τ = 1 := by
    unfold θ τ d
    field_simp [(sub_pos.mpr h3).ne']
    ring
  have hb : θ ≤ 1/2 := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) hu]
  refine ⟨q,⟨k/2,by unfold q;omega⟩,h1.le,by unfold q;omega,θ,τ,ht,hb,hu,ha,?_⟩
  rw [Nat.cast_sub (by omega)]
  push_cast
  change θ + τ + (M-3)*M⁻¹ = 1
  unfold θ τ d
  field_simp [(sub_pos.mpr h3).ne']
  ring

theorem mixed_scale {a b t θ τ : ℝ} {q : ℕ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hpow : 2*θ + q*τ = 1) :
    (a * Real.sqrt t) ^ (2*θ) * (b*t) ^ ((q : ℝ)*τ) =
      (a ^ (2*θ) * b ^ ((q : ℝ)*τ)) * t ^ (1-θ) := by
  rw [Real.mul_rpow ha.le (by positivity), Real.mul_rpow hb.le ht.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, mul_mul_mul_comm, ← Real.rpow_add ht]
  rw [show (1/(2:ℝ)) * (2*θ) + q*τ = 1-θ by linarith]

/-- A common measure space for a single test subset. No interpolation theorem
is an input. The weights in the tail have absorbed their normalizing constants. -/
structure MomentData (m : ℕ) (θ D size value : ℝ) where
  q : ℕ
  τ : ℝ
  hm : 0 < m
  ht : 0 ≤ θ
  hu : 0 ≤ τ
  hpow : 2*θ + q*τ = 1
  hsum : θ + τ + ((m-3 : ℕ) : ℝ) * (m : ℝ)⁻¹ = 1
  Z : Type
  [ms : MeasurableSpace Z]
  μ : Measure Z
  g : Z → ℝ
  f : Fin (m-3) → Z → ℝ
  a : ℝ
  b : ℝ
  L : ℝ
  ha : 0 < a
  hb : 0 < b
  hL : 0 ≤ L
  hg : ∀ x, 0 ≤ g x
  hf : ∀ i x, 0 ≤ f i x
  ig : Integrable (fun x => g x ^ 2) μ
  iq : Integrable (fun x => g x ^ q) μ
  ih : ∀ i, Integrable (fun x => f i x ^ m) μ
  hg2 : (∫ x, g x ^ 2 ∂μ) ≤ (a * Real.sqrt size) ^ 2
  hgq : (∫ x, g x ^ q ∂μ) ≤ (b * size) ^ q
  hfm : ∀ i, (∫ x, f i x ^ m ∂μ) ≤ 1
  majorize : value ≤ L * ∫ x, g x * ∏ i, f i x ∂μ
  constants : L * (a ^ (2*θ) * b ^ ((q : ℝ)*τ)) ≤ D

theorem MomentData.bound {m : ℕ} {θ D size value : ℝ} (H : MomentData m θ D size value)
    (hs : 0 < size) : value ≤ D * size ^ (1-θ) := by
  let _ := H.ms
  have ht := mixed_integral (I := Fin (m-3)) H.hm H.ht H.hu H.hpow
    (by rw [Fintype.card_fin]; exact H.hsum)
    (mul_pos H.ha (Real.sqrt_pos.mpr hs)) (mul_pos H.hb hs)
    H.g H.f H.hg H.hf H.ig H.iq H.ih H.hg2 H.hgq H.hfm
  rw [mixed_scale H.ha H.hb hs H.hpow] at ht
  refine H.majorize.trans ((mul_le_mul_of_nonneg_left ht H.hL).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right H.constants (by positivity)

variable {r : ℕ} {R : Regime r} {θ B Ksel Kmass : ℝ}

theorem Selection.single_of_moments (S : Selection R θ B Ksel Kmass)
    (h : ∀ e ∈ univ \ S.high, ∀ y, ∀ a : FiniteCondition r,
      ∀ J ⊆ Law.atom S.d (univ.erase e) y, J.Nonempty →
      Nonempty (MomentData (r+2) θ S.D J.card (∑ x ∈ J, piece (S.slice e y) S.u S.w a x))) :
    S.SingleEstimate := by
  intro e he y a J hJ
  by_cases hj : J.Nonempty
  · obtain ⟨H⟩ := h e he y a J hJ hj
    exact H.bound (by exact_mod_cast card_pos.mpr hj)
  · rw [not_nonempty_iff_eq_empty.mp hj,sum_empty]
    exact mul_nonneg S.hD.le (Real.rpow_nonneg (by positivity) _)

end Bourgain
