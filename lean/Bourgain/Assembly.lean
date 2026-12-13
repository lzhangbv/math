import Bourgain.Analytic
import Bourgain.Tail

/-! Moment induction with the selection construction as a parameter.
Bourgain.Main supplies it using the preceding even moment. -/
noncomputable section
open MeasureTheory
namespace Bourgain

def rootMoment (k : ℕ) {n : ℕ} (a : Circle n → ℝ) :=
  energy k point a ^ ((↑(2*k : ℕ) : ℝ)⁻¹)

/-- The selection property for one induction step. The parameters are
uniform in the radius, the coefficient vector and its support. A proof must
construct the selection and exhibit the cellwise injections and row data. -/
def SelectionStep (k : ℕ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ ≤ 1/2 →
  ∃ (R : Regime (2*k-2)) (Ksel Kmass M : ℝ), 1 ≤ M ∧
    ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℝ, Extremal k a →
      M ^ (2*k) < energy k point a →
      ∃ S : Selection R θ (rootMoment k a) Ksel Kmass, S.HasRows n

theorem extremalBound_of_selection (h : TheoremB) {k : ℕ} (hk : 3 ≤ k) (hs : SelectionStep k) :
    ExtremalBound k := by
  obtain ⟨q,⟨l,hl⟩,hq,hqk,θ,τ,hθ,ht,hu,hpow,hsum⟩ := interpolation_parameters hk
  rw [show q = 2*l by omega] at hpow
  obtain ⟨R,Ksel,Kmass,M,hM',make⟩ := hs θ hθ ht
  have hM := zero_lt_one.trans_le hM'
  let Kop := overhead (2*k-2) θ
  let L := Ksel + (Real.log (2*((budget h R : ℝ)+1)) + Kop) + Kmass
  let C := max M (Real.exp (L / (2*θ)))
  refine ⟨C, hM.trans_le (le_max_left _ _), fun n hn a ha => ?_⟩
  by_cases hsmall : energy k point a ≤ M ^ (2*k)
  · exact hsmall.trans (pow_le_pow_left₀ hM.le (le_max_left _ _) _)
  have hlarge := lt_of_not_ge hsmall
  obtain ⟨S,hS⟩ := make n hn a ha hlarge
  have he : 0 < energy k point a := lt_trans (by positivity) hlarge
  have hb : 0 < rootMoment k a := Real.rpow_pos_of_pos he _
  have heq : rootMoment k a ^ (2*k) = energy k point a :=
    Real.rpow_inv_natCast_pow he.le (by omega)
  have hop := S.single_of_rows hS hk hn ha heq.symm (by omega : 0 < l) (by omega)
    hθ hu hpow hsum
  have hh : Real.log (rootMoment k a) ≤ L / (2*θ) :=
    (le_div_iff₀ (by positivity)).mpr (by
      rw [mul_comm]
      exact h.selected_bound hθ (by linarith) S hop)
  have hC : rootMoment k a ≤ C :=
    ((Real.log_le_iff_le_exp hb).mp hh).trans (le_max_right _ _)
  exact heq.symm.le.trans (pow_le_pow_left₀ hb.le hC _)

/-- Assembly lemma. The theorem selection_step discharges the second argument. -/
theorem theoremA_of_cover_and_selection (h : TheoremB)
    (construct : ∀ k : ℕ, 3 ≤ k →
      (∀ j : ℕ, 2 ≤ j → j < k → EnergyBound j) → SelectionStep k) : TheoremA :=
  theoremA_of_extremal_step fun k hk ih => extremalBound_of_selection h hk (construct k hk ih)

/-- The usual full-circle statement in the notation of Theorem A. -/
theorem TheoremA.full_circle (h : TheoremA) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℂ,
      lpNorm (series point a) (ENNReal.ofReal p) volume ≤ C * Real.sqrt (∑ i, ‖a i‖ ^ 2) := by
  obtain ⟨C,hC,hp'⟩ := h p hp
  exact ⟨C,hC,fun n hn => hp' (Circle n) n point (point_circle hn)⟩

end Bourgain
