import Bourgain.LowerMoments
import Bourgain.Cover

/-! The uniform bound for degenerate tuples from the preceding even moment. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {n m k : ℕ} {a : Circle n → ℝ}

def subsumWeight (a : Circle n → ℝ) (s : Finset (Fin m)) (x : Fin m → Circle n) :=
  if (∑ i ∈ s, point (x i)) = 0 then zeroWeight m a x else 0

theorem subsum_factor (a : Circle n → ℝ) (s : Finset (Fin m)) :
    ∑ x, subsumWeight a s x =
      indexMass {i // i ∈ s} a * indexMass {i // i ∉ s} a := by
  let p (i : Fin m) := i ∈ s
  let e := Equiv.piEquivPiSubtypeProd p (fun _ => Circle n)
  unfold indexMass
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type' ]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  let u := ∑ i : {i // i ∈ s}, point (x i)
  let v := ∑ i : {i // i ∉ s}, point (x i)
  have hu : (∑ i ∈ s, point (x i)) = u :=
    sum_subtype s (fun i => Iff.rfl) (fun i => point (x i))
  have hv : tupleSum m point x = u + v :=
    by
      convert! (Fintype.sum_subtype_add_sum_subtype p (fun i => point (x i))).symm using 2
      unfold u
      congr 2
      exact Subsingleton.elim _ _
  have ha : tupleProd m a x = (∏ i : {i // i ∈ s}, a (x i)) * ∏ i : {i // i ∉ s}, a (x i) :=
    by
      convert! (Fintype.prod_subtype_mul_prod_subtype p (fun i => a (x i))).symm using 2
      congr 2
      exact Subsingleton.elim _ _
  change subsumWeight a s x = (if u = 0 then ∏ i : {i // i ∈ s}, a (x i) else 0) *
    (if v = 0 then ∏ i : {i // i ∉ s}, a (x i) else 0)
  unfold subsumWeight zeroWeight
  rw [hu,hv,ha]
  by_cases h : u = 0 <;> simp [h]

theorem subsum_le (hn : 1 ≤ n) (ha : ∀ i, 0 ≤ a i) (s : Finset (Fin (k+k)))
    (hs : s.Nonempty) (hu : s ≠ univ) :
    ∑ x, subsumWeight a s x ≤ (1 + energy (k-1) point a)^2 := by
  rw [subsum_factor]
  have h1 : 0 < s.card := card_pos.mpr hs
  have h2 : s.card < k+k := by
    have hh := card_lt_card (show s ⊂ univ from ⟨subset_univ _, fun h =>
      hu (Subset.antisymm (subset_univ _) h)⟩)
    simpa using hh
  have hx : Fintype.card {i // i ∈ s} = s.card := Fintype.card_coe s
  have hy : Fintype.card {i // i ∉ s} = k+k-s.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ s),Fintype.card_fin,hx]
  by_cases h : s.card = 1
  · rw [indexMass_one _ (hx.trans h) hn, zero_mul]
    exact sq_nonneg _
  by_cases h' : k+k-s.card = 1
  · rw [indexMass_one _ (hy.trans h') hn, mul_zero]
    exact sq_nonneg _
  rw [sq]
  have hu' := indexMass_le {i // i ∈ s} (j := k-1) (by omega) ha
  have hv' := indexMass_le {i // i ∉ s} (j := k-1) (by omega) ha
  exact mul_le_mul hu' hv' (indexMass_nonneg _ ha) ((indexMass_nonneg _ ha).trans hu')

def bad (x : Fin m → Circle n) : ℝ :=
  if Nondegenerate (fun i => point (x i)) then 0 else 1

theorem degenerate_mass_le (hn : 1 ≤ n) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    ∑ x, zeroWeight (k+k) a x * bad x ≤
      (2 : ℝ)^(k+k) * (1 + energy (k-1) point a)^2 := by
  let F (s : Finset (Fin (k+k))) (x : Fin (k+k) → Circle n) :=
    if s.Nonempty ∧ s ≠ univ then subsumWeight a s x else 0
  have hf (s : Finset (Fin (k+k))) (x : Fin (k+k) → Circle n) : 0 ≤ F s x := by
    unfold F subsumWeight
    split_ifs <;> first | exact le_rfl | exact zeroWeight_nonneg _ ha _
  have hx (x : Fin (k+k) → Circle n) : zeroWeight (k+k) a x * bad x ≤ ∑ s, F s x := by
    have hh : 0 ≤ ∑ s, F s x := sum_nonneg fun _ _ => hf _ _
    by_cases hz : tupleSum (k+k) point x = 0
    · unfold bad
      split
      · simpa using hh
      next h =>
        have he : ¬ ∀ s : Finset (Fin (k+k)), s.Nonempty → s ≠ univ →
            ∑ i ∈ s, point (x i) ≠ 0 := fun e => h ⟨hz,e⟩
        push Not at he
        obtain ⟨s,hs,hu,he⟩ := he
        have heq : F s x = zeroWeight (k+k) a x := by simp [F,hs,hu,subsumWeight,he]
        rw [mul_one,← heq]
        exact single_le_sum (fun s _ => hf s x) (mem_univ _)
    · simpa [zeroWeight,hz] using hh
  refine (sum_le_sum fun x _ => hx x).trans ?_
  rw [sum_comm]
  have hs (s : Finset (Fin (k+k))) : ∑ x, F s x ≤ (1 + energy (k-1) point a)^2 := by
    by_cases h : s.Nonempty ∧ s ≠ univ
    · simpa only [F, ite_eq_left h] using subsum_le hn ha s h.1 h.2
    · simp [F,h,sq_nonneg]
  simpa only [card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat] using sum_le_card_nsmul univ _ _ (fun s _ => hs s)

theorem degenerate_probability_le (hn : 1 ≤ n) (ha : a ∈ evenUnit n)
    (hpos : 0 < energy k point a) :
    ∑ x, (momentLaw k ha hpos).p x * bad x.val ≤
      (2 : ℝ)^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a := by
  simp only [momentLaw,div_mul_eq_mul_div,← sum_div]
  rw [sum_support _ ha.1]
  exact div_le_div_of_nonneg_right (degenerate_mass_le hn ha.1 k) hpos.le

/-- The implied constant is chosen before n, the support and the weights. -/
theorem EnergyBound.degenerate (h : EnergyBound (k-1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℝ, ∀ ha : a ∈ evenUnit n,
      ∀ hpos : 0 < energy k point a,
      (∑ x, (momentLaw k ha hpos).p x * bad x.val) ≤ C / energy k point a := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨2^(k+k) * (1+L^(2*(k-1)))^2, by positivity, fun n hn a ha hp => ?_⟩
  have he := h (Circle n) n point (point_circle hn) a ha.1
  rw [ha.2.2, one_pow, mul_one] at he
  have hn' : 0 ≤ energy (k-1) point a := by
    rw [energy_zero_sum _ a ha.2.1]
    exact sum_nonneg fun _ _ => zeroWeight_nonneg _ ha.1 _
  refine (degenerate_probability_le hn ha hp).trans (div_le_div_of_nonneg_right ?_ hp.le)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl he) 2) (by positivity)

end Bourgain
