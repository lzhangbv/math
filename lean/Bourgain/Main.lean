import Bourgain.Select

/-! From the two-free-summand covering theorem to uniform finite moments
and the uniform bound on the standard two-torus. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {r k n m : ℕ} {θ : ℝ} {a : Circle n → ℝ}

theorem Parameters.from_window (D : Parameters r θ) (hm : m = r+2)
    (hn : 0 < n) (ha : a ∈ evenUnit n) {V H : ℝ} (hV : 1 ≤ V) (hH : 1 ≤ H)
    (o : Circle n) (P : Law ↥(support m a))
    (hp : ∀ x, V^m * P.p x = zeroWeight m a x.val)
    (hw : D.δ ≤ P.prob (univ.filter fun x => localized D.c D.C H o x.val)) :
    ∃ A : Selection D.regime θ V D.slack (-Real.log D.δ), A.HasRows n := by
  subst m
  let E := univ.filter fun x : ↥(support (r+2) a) => localized D.c D.C H o x.val
  have he : E.Nonempty := by
    by_contra! h
    have hu : P.prob E = 0 := by rw [h,Law.prob,sum_empty]
    exact (D.hδ.trans_le hw).ne' hu
  let X (x : ↥E) := x.val.val
  have hin : Function.Injective X := Subtype.val_injective.comp Subtype.val_injective
  have hv := zero_lt_one.trans_le hV
  refine D.select hn ha hH hV (mul_le_mul_of_nonneg_left hw (pow_nonneg hv.le _))
    o X hin (P.given E he) ?_ (fun x => (mem_filter.mp x.property).2)
  intro x
  change V^(r+2) * P.prob E * (P.p x.val / P.prob E) = _
  rw [mul_assoc,mul_div_cancel₀ _ (P.prob_pos he).ne',hp,zeroWeight,
    ite_eq_left (support_zero_sum _ x.val)]
  rfl

/-- The selection uses only the preceding even moment. -/
theorem selection_step (hk : 3 ≤ k) (prev : EnergyBound (k-1)) : SelectionStep k := by
  intro θ ht _
  obtain ⟨c,C,δ,M,hc,hC,_,hd,hM,hw⟩ := window hk prev
  let D : Parameters (2*k-2) θ := ⟨by omega,ht,c,C,hc,hC,δ,hd⟩
  refine ⟨D.regime,D.slack,-Real.log D.δ,M,hM,?_⟩
  intro n hn a ha hbig
  have he := (one_le_pow₀ (n := 2*k) hM).trans hbig.le
  have hp := zero_lt_one.trans_le he
  have hV : 1 ≤ rootMoment k a := Real.one_le_rpow he (by positivity)
  have hpow : rootMoment k a ^ (k+k) = energy k point a := by
    rw [← two_mul]
    exact Real.rpow_inv_natCast_pow hp.le (by omega)
  obtain ⟨H,o,hH,hwin⟩ := hw n hn a ha hbig hp
  refine D.from_window (m := k+k) (by omega) hn ha.1 hV hH o (momentLaw k ha.1 hp) ?_ hwin
  intro x
  rw [hpow]
  exact mul_div_cancel₀ _ hp.ne'

/-- The sole hypothesis is the explicit lattice cover in Theorem B. -/
theorem theoremA_of_theoremB (h : TheoremB) : TheoremA :=
  theoremA_of_cover_and_selection h (fun k hk ih => selection_step hk (ih (k-1) (by omega) (by omega)))

/-- Theorem A on the entire lattice circle in the notation of the paper. -/
theorem TheoremB.full_circle (h : TheoremB) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℂ,
      MeasureTheory.lpNorm (series point a) (ENNReal.ofReal p) MeasureTheory.volume ≤
        C * Real.sqrt (∑ x, ‖a x‖ ^ 2) :=
  (theoremA_of_theoremB h).full_circle p hp

end Bourgain
