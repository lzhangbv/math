import Bourgain.Realize
import Bourgain.NoSingleton

/-! All parameters for the cover and the selection objective are fixed
before the radius and the extremizer. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
open Pattern

structure Parameters (r : ℕ) (θ : ℝ) where
  hr : 4 ≤ r
  ht : 0 < θ
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : c < C
  δ : ℝ
  hδ : 0 < δ

namespace Parameters
variable {r n : ℕ} {θ : ℝ} (D : Parameters r θ)

def gain (_ : Parameters r θ) := sigma θ (univ \ high (r+2)).card
theorem gain_pos : 0 < D.gain := sigma_pos D.ht (by exact_mod_cast card_pos.mpr (edge r))

def penalty := (rate (r+2)+1)/D.gain
def loss := 2/D.gain
def budget := D.penalty * (((r+2 : ℕ) : ℝ) * (2*D.C))
def u (s : ℕ) := 20*D.budget*((s : ℝ)+1)
def slack := 4*D.gain*(((r+2 : ℕ) : ℝ)+D.loss)

theorem posC : 0 < D.C := D.hc.trans D.hC
theorem posP : 0 < D.penalty := div_pos (by linarith [rate_nn (r+2)]) D.gain_pos
theorem posL : 0 < D.loss := div_pos (by norm_num) D.gain_pos
theorem posU : 0 < D.budget := by
  have := D.posP
  have := D.posC
  unfold budget
  positivity
theorem posu (s : ℕ) : 0 < D.u s := by
  have := D.posU
  unfold u
  positivity

def regime : Regime r where
  many := D.hr
  c := D.c
  C := 2*D.C
  hc := D.hc
  hC := by linarith [D.hC,D.posC]
  A s := ((r+2 : ℕ) : ℝ)*(Real.exp (D.u s)*(2*D.C))
  η s := 1/((s:ℝ)+1)
  hA s := by have h := D.posC; positivity
  hη s := by positivity
  tendsto := tendsto_one_div_add_atTop_nhds_zero_nat

theorem tail_budget (s : ℕ) (H : ℝ) :
    20*(D.budget * H)/D.u s = D.regime.η s * H := by
  change _ = 1 / ((s : ℝ)+1) * H
  have hu := D.posU
  unfold u
  field_simp

theorem score {p Q W : ℝ}
    (h : -D.loss * Real.log p - 4*(((r+2 : ℕ) : ℝ)+D.loss) ≤ Q - D.penalty*W) :
    (rate (r+2)+1)*W + 2*(-Real.log p) ≤ D.gain*Q + D.slack := by
  have h1 : D.gain * D.penalty = rate (r+2)+1 := mul_div_cancel₀ _ D.gain_pos.ne'
  have h2 : D.gain * D.loss = 2 := mul_div_cancel₀ _ D.gain_pos.ne'
  unfold slack
  linarith [mul_le_mul_of_nonneg_left h D.gain_pos.le,congrArg (· * W) h1,
    congrArg (· * Real.log p) h2]

theorem log_bound {V Z p : ℝ} (hV : 1 ≤ V) (hp : 0 < p)
    (hz : V^(r+2) * D.δ ≤ Z) :
    ((r+2 : ℕ) : ℝ) * Real.log V - (-Real.log p) - (-Real.log D.δ) ≤ Real.log (Z*p) := by
  have hv := zero_lt_one.trans_le hV
  have hd := D.hδ
  have h := Real.log_le_log (show 0 < V^(r+2)*D.δ*p by positivity)
    (mul_le_mul_of_nonneg_right hz hp.le)
  rw [Real.log_mul (by positivity) hp.ne',Real.log_mul (by positivity) hd.ne',Real.log_pow] at h
  linarith

end Parameters
end Bourgain
