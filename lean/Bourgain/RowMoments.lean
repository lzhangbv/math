import Bourgain.SingleCondition
import Bourgain.Reduction

noncomputable section
open MeasureTheory Finset
namespace Bourgain

variable {n k : ℕ} {a : Circle n → ℝ}

/-- Uniform moment control on a single normalized row, which need not be even. -/
theorem Extremal.row_top (hk : 0 < k) (hn : 0 < n) (h : Extremal k a)
    {B : ℝ} (hb : 0 < B) (he : energy k point a = B ^ (2*k))
    (f : Circle n → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∑ i, f i ^ 2 = 1) :
    energy k point f ≤ (2*B) ^ (2*k) := by
  obtain ⟨g,hg,hs,hl,hh⟩ := even_envelope k (point_circle hn) f hf
  have hm (b : Circle n → ℝ) (h' : Extremal k b) : energy k point b ≤ B ^ (2*k) :=
    (h.2 h'.1).trans_eq he
  refine hh.trans ((ExtremalBound.homogeneous hk hm g hg hs).trans ?_)
  rw [hu, mul_one] at hl
  rw [mul_pow,mul_comm (2^(2*k) : ℝ),pow_mul (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (hl.trans (by norm_num)) _) (by positivity)

theorem energy_smaller {ι : Type} [Fintype ι] {q : ℕ} (hq : 0 < q) (hqk : q ≤ k)
    {v : ι → Freq} {f : ι → ℝ} {D : ℝ} (hd : 0 < D)
    (he : energy k v f ≤ D^(2*k)) :
    energy q v f ≤ (2*D) ^ (2*q) := by
  let g := fun i => D⁻¹ * f i
  have hh : energy k v g ≤ 1 := by
    unfold g
    rw [energy_scale, inv_pow]
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using he)
  let F := series v (fun i => (g i : ℂ))
  have hint (j : ℕ) : Integrable (fun t => ‖F t‖ ^ (2*j)) volume :=
    ((series_continuous _ _).norm.pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu : energy q v g ≤ 2 := by
    rw [energy_integral]
    calc
      _ ≤ ∫ t, (1 + ‖F t‖ ^ (2*k)) := by
        apply integral_mono (hint q) ((integrable_const _).add (hint k))
        intro t
        change ‖F t‖ ^ (2*q) ≤ 1 + ‖F t‖ ^ (2*k)
        rcases le_total ‖F t‖ 1 with h|h
        · exact (pow_le_one₀ (norm_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
      _ ≤ _ := by
        rw [integral_add (integrable_const _) (hint _),integral_const,probReal_univ,one_smul]
        rw [energy_integral] at hh
        exact (add_le_add le_rfl hh).trans (by norm_num)
  unfold g at hu
  rw [energy_scale,inv_pow,inv_mul_le_iff₀ (by positivity)] at hu
  rw [mul_pow,mul_comm]
  have hq' : (2 : ℝ) ≤ 2^(2*q) :=
    by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ 2*q)
  exact hu.trans (mul_le_mul_of_nonneg_left hq' (by positivity))

theorem Extremal.row_moment (hk : 0 < k) (hn : 0 < n) (h : Extremal k a)
    {B : ℝ} (hb : 0 < B) (he : energy k point a = B ^ (2*k))
    {q : ℕ} (hq : 0 < q) (hqk : q ≤ k)
    (f : Circle n → ℝ) (hf : ∀ i, 0 ≤ f i) (hu : ∑ i, f i ^ 2 = 1) :
    energy q point f ≤ (4*B) ^ (2*q) := by
  rw [show (4:ℝ)*B = 2*(2*B) by ring]
  exact energy_smaller hq hqk (by positivity) (h.row_top hk hn hb he f hf hu)

end Bourgain
