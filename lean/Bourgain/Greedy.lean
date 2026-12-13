import Bourgain.Surprise

/-! Comparing the test objective at R and R ∪ {b}, for any fixed conditioned law. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law
variable {Ω I B : Type} [Fintype Ω] [Fintype I] [Fintype B] (P : Law Ω)
  (A : I → Ω → Finset B)

def labels (R : Finset B) (i : I) (x : Ω) := A i x ∩ R

def rowCost (R : Finset B) := ∑ i, ∑ x, P.p x * ((labels A R i x).card : ℝ)

def objective (penalty : ℝ) (R : Finset B) :=
  (∑ i, P.labelEntropy (labels A R i)) - penalty * P.rowCost A R

omit [Fintype I] [Fintype B] [Fintype Ω] in
theorem labels_insert_iff (R : Finset B) (b : B) (i : I) (x y : Ω) :
    labels A (insert b R) i x = labels A (insert b R) i y ↔
      reveal (labels A R i) (A i) b x = reveal (labels A R i) (A i) b y := by
  simp only [reveal,labels,Prod.mk.injEq,decide_eq_decide]
  constructor
  · intro h
    constructor
    · ext a
      have hh := (Finset.ext_iff.mp h) a
      simp only [mem_inter,mem_insert] at *
      grind
    · simpa using (Finset.ext_iff.mp h) b
  · rintro ⟨h,hb⟩
    ext a
    have hh := (Finset.ext_iff.mp h) a
    simp only [mem_inter,mem_insert] at *
    grind

omit [Fintype I] [Fintype B] in
theorem label_entropy_insert (R : Finset B) (b : B) (i : I) :
    P.labelEntropy (labels A (insert b R) i) =
      P.labelEntropy (reveal (labels A R i) (A i) b) := by
  have he (x : Ω) : P.labelMass (labels A (insert b R) i) (labels A (insert b R) i x) =
      P.labelMass (reveal (labels A R i) (A i) b) (reveal (labels A R i) (A i) b x) := by
    unfold labelMass
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    have hh := labels_insert_iff A R b i y x
    split_ifs <;> first | rfl | tauto
  unfold labelEntropy
  simp_rw [he]

omit [Fintype B] in
theorem rowCost_insert (R : Finset B) (b : B) :
    P.rowCost A (insert b R) - P.rowCost A R ≤
      ∑ i, ∑ x, P.p x * (if b ∈ A i x then (1:ℝ) else 0) := by
  unfold rowCost
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (P.pos x).le
  split
  next hb =>
    have h : labels A (insert b R) i x ⊆ insert b (labels A R i x) := by
      unfold labels; grind
    have hc := (card_le_card h).trans (card_insert_le _ _)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : (labels A (insert b R) i x).card ≤ 1 + (labels A R i x).card)
  next hb =>
    have h : labels A (insert b R) i x = labels A R i x := by unfold labels; grind
    rw [h,sub_self]

omit [Fintype B] in
theorem greedy_of_max {penalty : ℝ} (hp : 0 ≤ penalty) {R : Finset B}
    (h : ∀ Q, P.objective A penalty Q ≤ P.objective A penalty R) :
    P.Greedy (labels A R) A penalty := by
  intro b
  simp_rw [← P.label_entropy_insert A R b, sum_sub_distrib]
  have hm := h (insert b R)
  unfold objective at hm
  linarith [mul_le_mul_of_nonneg_left (P.rowCost_insert A R b) hp]

theorem greedy_exists {penalty : ℝ} (hp : 0 ≤ penalty) :
    ∃ R, 0 ≤ P.objective A penalty R ∧ P.Greedy (labels A R) A penalty := by
  obtain ⟨R,_,hm⟩ := exists_max_image univ (P.objective A penalty) univ_nonempty
  have hh : P.objective A penalty ∅ = 0 := by
    simp [objective,rowCost,labels,labelEntropy,labelMass,P.total]
  exact ⟨R, hh.symm.le.trans (hm ∅ (mem_univ _)),
    P.greedy_of_max A hp fun Q => hm Q (mem_univ _)⟩

theorem thresholds {penalty K U : ℝ} (hp : 0 ≤ penalty)
    (p : B → ℕ) (hK : ∀ i x, ∑ b ∈ A i x, Real.log (p b) ≤ K)
    (hU : 0 < U) (hbudget : penalty * (Fintype.card I * K) ≤ U) :
    ∃ R, 0 ≤ P.objective A penalty R ∧
    ∃ E : Finset Ω, (19:ℝ)/20 ≤ ∑ x ∈ E, P.p x ∧
    ∃ S : I → Finset B → ℝ → Finset ℕ, ∀ u : ℝ, 0 < u →
      (∀ i x, primeWeight (S i (labels A R i x) u) ≤ Real.exp u * K) ∧
      ∀ x ∈ E, (∑ i, primeWeight ((A i x).image p \ S i (labels A R i x) u)) ≤ 20*U/u := by
  obtain ⟨R,hR,hg⟩ := P.greedy_exists A hp
  exact ⟨R,hR,P.common_pools _ A p hp hg hK hU hbudget⟩

end Bourgain.Law
