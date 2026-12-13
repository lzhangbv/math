import Bourgain.Duality

/-! A finite alternative to operator interpolation. A restricted estimate with
exponent 1-θ gives the strong dual sum of exponent 2/θ, losing a factor two in
the entropy gain relative to the full operator interpolation. -/
noncomputable section
open Finset
namespace Bourgain
variable {Ω : Type} {D θ : ℝ}

theorem restricted_min (hD : 0 < D) (hθ : 0 < θ) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (h : t * x ≤ D * t ^ (1-θ)) :
    (x / D) ^ (2/θ) ≤ 1 / t^2 := by
  have hr : x / D ≤ t ^ (-θ) := by
    rw [div_le_iff₀ hD]
    apply le_of_mul_le_mul_left _ ht
    rw [show 1-θ = 1+ -θ by ring, Real.rpow_add ht, Real.rpow_one] at h
    exact h.trans_eq (by ring)
  refine (Real.rpow_le_rpow (div_nonneg hx hD.le) hr (by positivity : 0 ≤ 2/θ)).trans_eq ?_
  rw [← Real.rpow_mul ht.le, show -θ*(2/θ) = -(↑(2 : ℕ) : ℝ) by push_cast; field_simp,
    Real.rpow_neg ht.le, Real.rpow_natCast, one_div]

theorem restricted_sum (hD : 0 < D) (hθ : 0 < θ) (A : Ω → ℝ) (hA : ∀ x, 0 ≤ A x)
    (s : Finset Ω)
    (h : ∀ t ⊆ s, (∑ i ∈ t, A i) ≤ D * (t.card : ℝ) ^ (1-θ)) :
    (∑ i ∈ s, (A i / D) ^ (2/θ)) ≤ 2 - 2 / ((s.card : ℝ) + 1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image s A hs
      have hss : s.erase i ⊂ s := erase_ssubset hi
      have hl := ih (s.erase i) hss (fun t ht => h t (ht.trans (erase_subset _ _)))
      have hn : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
      have ht : 0 < (s.card : ℝ) := by linarith
      have hmi : (s.card : ℝ) * A i ≤ ∑ j ∈ s, A j := by
        simpa using sum_le_sum (s := s) (f := fun _ => A i) (g := A) hmin
      have hu := restricted_min hD hθ ht (hA i) (hmi.trans (h s (Subset.refl s)))
      have hc : ((s.erase i).card : ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hi
      rw [hc] at hl
      have hgap : 1 / (s.card : ℝ)^2 ≤ 2 / s.card - 2 / ((s.card : ℝ)+1) := by
        field_simp
        linarith
      rw [← sum_erase_add _ _ hi]
      linarith
    · simp [not_nonempty_iff_eq_empty.mp hs]

/-- In all finite fibers the normalized dual bound follows from tests by
indicators only, with a factor of two in D. -/
theorem restricted_duality (hD : 0 < D) (hθ : 0 < θ) (ht : θ ≤ 1)
    (A : Ω → ℝ) (hA : ∀ x, 0 ≤ A x) (s : Finset Ω)
    (h : ∀ t ⊆ s, (∑ i ∈ t, A i) ≤ D * (t.card : ℝ) ^ (1-θ)) :
    (∑ i ∈ s, (A i / (2*D)) ^ (2/θ)) ≤ 1 := by
  have he (i : Ω) : (A i / (2*D)) ^ (2/θ) = (A i / D) ^ (2/θ) / (2 : ℝ) ^ (2/θ) := by
    rw [show A i / (2*D) = A i / D / 2 by ring]
    exact Real.div_rpow (div_nonneg (hA i) hD.le) (by norm_num) _
  simp_rw [he, ← sum_div]
  rw [div_le_iff₀ (by positivity), one_mul]
  have hh := restricted_sum hD hθ A hA s h
  have hp : 1 ≤ 2/θ := (le_div_iff₀ hθ).mpr (by linarith)
  have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hp
  rw [Real.rpow_one] at hc
  exact hh.trans ((sub_le_self _ (by positivity)).trans hc)

end Bourgain
