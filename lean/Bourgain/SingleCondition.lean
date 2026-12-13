import Bourgain.FiniteMixed

/-! A one-condition count for arbitrary (nonnegative) normalized rows. -/
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Bourgain

variable {n r : ℕ} {ι J : Type} [Fintype ι] [Fintype J] {v : ι → Freq}

omit [Fintype J] in
theorem simultaneous_spectrum (a : FiniteCondition r) (v : ι → Freq) (k l : ℕ) (i j : Fin r) :
    ∃ s : Finset LiftFreq,
    (∀ p x, outputFreq a v p + tailFreq a v x ∈ s) ∧
    (∀ p q, outputFreq a v p - outputFreq a v q ∈ s) ∧
    spectrum l (outputFreq a v) ⊆ s ∧
    (∀ b, spectrum k (slope (a.c b) ∘ v) ⊆ s) ∧
    ∀ x y z w, liftPair (a.c i) (a.c j) (tupleSum k v x) (tupleSum k v y) -
      liftPair (a.c i) (a.c j) (tupleSum k v z) (tupleSum k v w) ∈ s := by
  let A := univ.image (fun p : Output a v × (Fin r → ι) => outputFreq a v p.1 + tailFreq a v p.2)
  let B := univ.image (fun p : Output a v × Output a v => outputFreq a v p.1 - outputFreq a v p.2)
  let C := spectrum l (outputFreq a v)
  let D := univ.biUnion (fun b => spectrum k (slope (a.c b) ∘ v))
  let P := fun p : (Fin k → ι) × (Fin k → ι) =>
    liftPair (a.c i) (a.c j) (tupleSum k v p.1) (tupleSum k v p.2)
  let T := (Fin k → ι) × (Fin k → ι)
  let E := univ.image (fun p : T × T => P p.1 - P p.2)
  refine ⟨A ∪ (B ∪ (C ∪ (D ∪ E))), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p x => mem_union_left _ (mem_image.mpr ⟨(p,x),mem_univ _,rfl⟩)
  · exact fun p q => mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(p,q),mem_univ _,rfl⟩))
  · exact fun _ h => mem_union_right _ (mem_union_right _ (mem_union_left _ h))
  · intro b _ h
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_left _
      (mem_biUnion.mpr ⟨b,mem_univ _,h⟩))))
  · intro x y z w
    exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
      (mem_image.mpr ⟨((x,y),(z,w)),mem_univ _,rfl⟩))))

/-- The restricted estimate of §5, with half the interpolation parameter.
Here the factor D is left in the endpoint normalization for direct reuse. -/
theorem single_condition {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {θ τ : ℝ} (ht : 0 ≤ θ) (hu : 0 ≤ τ)
    (hpow : 2*θ + ((2*l : ℕ) : ℝ)*τ = 1)
    (hsum : θ + τ + ((r-1 : ℕ) : ℝ) * ((2*k : ℕ) : ℝ)⁻¹ = 1)
    (a : FiniteCondition r) (hv : OnCircle n v) [Nonempty J]
    (f g : J → ι → ℝ) (h : Fin r → ι → ℝ)
    (hf : ∀ j, ∑ i, f j i ^ 2 = 1) (hg : ∀ j, ∑ i, g j i ^ 2 = 1)
    (hd : ∀ i j j', f j i ≠ 0 → f j' i ≠ 0 → j = j')
    (nf : ∀ j i, 0 ≤ f j i) (ng : ∀ j i, 0 ≤ g j i)
    {C : ℝ} (hc : 0 < C)
    (ef : ∀ j, energy (2*l) v (f j) ≤ (C^2)^(2*l))
    (eg : ∀ j, energy (2*l) v (g j) ≤ (C^2)^(2*l))
    (eh : ∀ i, energy k v (h i) ≤ C^(2*k)) :
    matchedMass a v (fun p => ∑ j, f j p.1 * g j p.2) h ≤
      C^r * (pairConstant r ^ (2*θ) * (pairConstant r * C^2) ^ (((2*l : ℕ) : ℝ)*τ)) *
        (Fintype.card J : ℝ)^(1-θ) := by
  obtain ⟨i,j,hij⟩ := a.separated
  have hne : i ≠ j := fun he => hij (congrArg a.c he)
  have hab : (a.c i : ℂ) ≠ a.c j := fun e => hij (Subtype.ext e)
  obtain ⟨s,hmatch,hsq,hhigh,hslopes,hpair⟩ := simultaneous_spectrum a v k l i j
  let w := fun p : ι × ι => ∑ j, f j p.1 * g j p.2
  let F := fun b : Fin r => fun ω : Sample s => liftSeries (slope (a.c b) ∘ v) (h b) ω
  let G := fun ω : Sample s => ‖pairSeries a v w ω‖
  let N := (Fintype.card J : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hm (b : Fin r) : (𝔼 x, ‖F b x‖ ^ (2*k)) ≤ C^(2*k) :=
    (slope_even k (a.c b) v (h b) (hslopes b)).le.trans (eh b)
  have hp : (𝔼 x, ‖F i x * F j x‖ ^ (2*k)) ≤ C^(2*k) * C^(2*k) := by
    rw [show (𝔼 x, ‖F i x * F j x‖ ^ (2*k)) = energy k v (h i) * energy k v (h j)
      from slopes_even hab k v v (h i) (h j) hpair]
    have hn : 0 ≤ energy k v (h j) := by
      rw [energy_integral]; exact MeasureTheory.integral_nonneg fun _ => by positivity
    exact mul_le_mul (eh i) (eh j) hn (by positivity)
  have hd0 := pairConstant_pos r
  have hg2 : (𝔼 ω, G ω ^ 2) ≤ (pairConstant r * Real.sqrt N)^2 := by
    rw [mul_pow, Real.sq_sqrt hN.le]
    refine (pair_series_L2 a hv f g hf hg hd hsq).trans (mul_le_mul_of_nonneg_right ?_ hN.le)
    unfold pairConstant
    nlinarith [Nat.cast_nonneg (α := ℝ) (delta r)]
  have hgq : (𝔼 ω, G ω ^ (2*l)) ≤ (pairConstant r * C^2 * N)^(2*l) := by
    refine (pair_series_high hl a v f g nf ng ef eg hhigh).trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_right_comm (pairConstant r)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hN.le
    unfold pairConstant
    linarith [Nat.cast_nonneg (α := ℝ) (delta r)]
  have hmixed := compress_bound hne F hc hm hp (by omega) ht hu hpow hsum
    (by positivity) (by positivity) G (fun _ => norm_nonneg _) hg2 hgq
  rw [mixed_scale hd0 (mul_pos hd0 (sq_pos_of_pos hc)) hN hpow,← mul_assoc] at hmixed
  exact (matches_le a v w h hmatch).trans hmixed

end Bourgain
