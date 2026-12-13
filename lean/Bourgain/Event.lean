import Bourgain.Greedy

/-! Maximize jointly over events and tests. Work with unnormalized atom masses
in the original probability space to control the effect of discarding a set. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law
variable {Ω I B : Type} [Fintype Ω] [Fintype I] [Fintype B] (P : Law Ω)

def prob (E : Finset Ω) := ∑ x ∈ E, P.p x

theorem prob_pos {E : Finset Ω} (he : E.Nonempty) : 0 < P.prob E :=
  sum_pos (fun _ _ => P.pos _) he

theorem prob_mono {E F : Finset Ω} (hf : F ⊆ E) : P.prob F ≤ P.prob E :=
  sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => (P.pos _).le)

theorem prob_le_one (E : Finset Ω) : P.prob E ≤ 1 :=
  (P.prob_mono (subset_univ E)).trans_eq P.total

def given (E : Finset Ω) (he : E.Nonempty) : Law ↥E where
  p x := P.p x / P.prob E
  pos x := div_pos (P.pos _) (P.prob_pos he)
  total := by rw [← sum_div,sum_coe_sort E P.p]; exact div_self (P.prob_pos he).ne'

variable (A : I → Ω → Finset B) (penalty L : ℝ)

def restricted (E : Finset Ω) (i : I) (x : ↥E) := A i x.val

def fiber (R : Finset B) (E : Finset Ω) (i : I) (x : Ω) :=
  E.filter fun y => labels A R i y = labels A R i x

def raw (R : Finset B) (E : Finset Ω) (x : Ω) :=
  ∑ i, (-Real.log (P.prob (fiber A R E i x)) - penalty * (labels A R i x).card)

def score (R : Finset B) (E : Finset Ω) :=
  (∑ x ∈ E, P.p x * P.raw A penalty R E x) / P.prob E +
    ((Fintype.card I : ℝ) + L) * Real.log (P.prob E)

omit [Fintype B] in
theorem raw_mono {F E : Finset Ω} (hf : F ⊆ E) (R : Finset B) {x : Ω} (hx : x ∈ F) :
    P.raw A penalty R E x ≤ P.raw A penalty R F x := by
  refine sum_le_sum fun i _ => sub_le_sub ?_ le_rfl
  exact neg_le_neg (Real.log_le_log
    (P.prob_pos ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩) (P.prob_mono (filter_subset_filter _ hf)))

omit [Fintype I] [Fintype B] in
theorem conditional_label {E : Finset Ω} (he : E.Nonempty) (R : Finset B) (i : I) (x : ↥E) :
    (P.given E he).labelMass (labels (restricted A E) R i)
      (labels (restricted A E) R i x) = P.prob (fiber A R E i x.val) / P.prob E := by
  have hh : P.prob (fiber A R E i x.val) =
      ∑ y : ↥E, if labels A R i y.val = labels A R i x.val then P.p y.val else 0 := by
    unfold prob fiber
    rw [sum_filter, sum_coe_sort E
      (fun y => if labels A R i y = labels A R i x.val then P.p y else 0)]
  rw [hh,labelMass,sum_filter, sum_div]
  refine sum_congr rfl fun y _ => ?_
  have hi : labels (restricted A E) R i y = labels A R i y.val := rfl
  have hj : labels (restricted A E) R i x = labels A R i x.val := rfl
  simp only [hi,hj,given,ite_div,zero_div]

omit [Fintype B] in
theorem score_eq {E : Finset Ω} (he : E.Nonempty) (R : Finset B) :
    P.score A penalty L R E =
    (P.given E he).objective (restricted A E) penalty R + L * Real.log (P.prob E) := by
  let Q := P.given E he
  let t := labels (restricted A E) R
  have heq (i : I) (x : ↥E) :
      -Real.log (Q.labelMass (t i) (t i x)) - penalty * (t i x).card =
        -Real.log (P.prob (fiber A R E i x.val)) - penalty * (labels A R i x.val).card +
          Real.log (P.prob E) := by
    rw [P.conditional_label A he R i x, Real.log_div
      (P.prob_pos (show (fiber A R E i x.val).Nonempty from
        ⟨x.val,mem_filter.mpr ⟨x.property,rfl⟩⟩)).ne' (P.prob_pos he).ne']
    change -_ - penalty * (labels A R i x.val).card = _
    ring
  have hid : Q.objective (restricted A E) penalty R =
      ∑ x : ↥E, Q.p x * ∑ i, (-Real.log (Q.labelMass (t i) (t i x)) -
        penalty * (t i x).card) := by
    unfold objective rowCost labelEntropy
    simp only [Finset.mul_sum, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    unfold t
    ring
  rw [hid]
  simp_rw [heq, sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,mul_add,sum_add_distrib]
  rw [← Finset.sum_mul, Q.total, one_mul]
  have hr : ∑ x : ↥E, Q.p x * P.raw A penalty R E x.val =
      (∑ x ∈ E, P.p x * P.raw A penalty R E x) / P.prob E := by
    simp only [Q,given,div_mul_eq_mul_div,← sum_div]
    rw [sum_coe_sort E (fun x => P.p x * P.raw A penalty R E x)]
  unfold score
  rw [← hr]
  unfold raw
  ring

theorem max_event (hpen : 0 ≤ penalty) :
    ∃ (E : Finset Ω) (he : E.Nonempty) (R : Finset B),
      0 ≤ P.score A penalty L R E ∧
      (∀ (F : Finset Ω), F.Nonempty → ∀ T, P.score A penalty L T F ≤ P.score A penalty L R E) ∧
      (P.given E he).Greedy (labels (restricted A E) R) (restricted A E) penalty := by
  have hne : (univ : Finset Ω).Nonempty := by
    by_contra h
    have ht := P.total
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at ht
    exact zero_ne_one ht
  let S := univ.filter (fun e : Finset Ω × Finset B => e.1.Nonempty)
  have hs : S.Nonempty := ⟨(univ,∅),mem_filter.mpr ⟨mem_univ _,hne⟩⟩
  obtain ⟨⟨E,R⟩,hER,hm⟩ := exists_max_image S (fun e => P.score A penalty L e.2 e.1) hs
  have he : E.Nonempty := (mem_filter.mp hER).2
  have hh (F : Finset Ω) (hf : F.Nonempty) (T : Finset B) :
      P.score A penalty L T F ≤ P.score A penalty L R E :=
    hm (F,T) (mem_filter.mpr ⟨mem_univ _,hf⟩)
  have h0 : P.score A penalty L ∅ univ = 0 := by
    simp [score,raw,prob,fiber,labels,P.total]
  refine ⟨E,he,R,h0.symm.le.trans (hh univ hne ∅),hh,?_⟩
  apply greedy_of_max _ _ hpen
  intro T
  have h := hh E he T
  rw [P.score_eq A penalty L he, P.score_eq A penalty L he] at h
  exact le_of_add_le_add_right h

omit [Fintype B] in
theorem weighted_score {E : Finset Ω} (he : E.Nonempty) (R : Finset B) :
    P.prob E * P.score A penalty L R E =
    (∑ x ∈ E, P.p x * P.raw A penalty R E x) +
      ((Fintype.card I : ℝ) + L) * (P.prob E * Real.log (P.prob E)) := by
  rw [score,mul_add,mul_div_cancel₀ _ (P.prob_pos he).ne']
  ring

omit [Fintype B] in
theorem partial_score {E F : Finset Ω} (he : E.Nonempty) (hf : F ⊆ E)
    (hL : 0 ≤ L) (R : Finset B) :
    (∑ x ∈ F, P.p x * P.raw A penalty R E x) +
      ((Fintype.card I : ℝ) + L) * (P.prob F * Real.log (P.prob E)) ≤
    P.prob F * P.score A penalty L R F + ((Fintype.card I : ℝ) + L) * P.prob E := by
  have hc : 0 ≤ (Fintype.card I : ℝ) + L := by positivity
  have he' := P.prob_pos he
  by_cases hn : F.Nonempty
  · have hf' := P.prob_pos hn
    have hh := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos he' hf')) hf'.le
    rw [Real.log_div he'.ne' hf'.ne', mul_sub, mul_sub,mul_div_cancel₀ _ hf'.ne'] at hh
    have hu : P.prob F * Real.log (P.prob E) ≤ P.prob F * Real.log (P.prob F) + P.prob E :=
      by linarith
    have hraw := sum_le_sum fun x hx =>
      mul_le_mul_of_nonneg_left (P.raw_mono A penalty hf R hx) (P.pos x).le
    rw [P.weighted_score A penalty L hn R]
    linarith [mul_le_mul_of_nonneg_left hu hc]
  · have hz : P.prob F = 0 := by rw [prob,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    rw [hz,not_nonempty_iff_eq_empty.mp hn,sum_empty]
    simpa using mul_nonneg hc he'.le

omit [Fintype B] in
/-- A retained subset of conditional probability at least one half loses
at most 4(card I + L) in the penalized score, even for very rare events. -/
theorem retained_score {E G : Finset Ω} (he : E.Nonempty) (hg : G ⊆ E)
    (hhalf : P.prob E ≤ 2 * P.prob G) (hL : 0 ≤ L) (R : Finset B)
    (h0 : 0 ≤ P.score A penalty L R E)
    (hmax : ∀ F : Finset Ω, F.Nonempty → P.score A penalty L R F ≤ P.score A penalty L R E) :
    -4 * ((Fintype.card I : ℝ) + L) ≤ P.score A penalty L R G := by
  have hc : 0 ≤ (Fintype.card I : ℝ) + L := by positivity
  have hpg : 0 < P.prob G := by linarith [P.prob_pos he]
  have hp : P.prob G + P.prob (E \ G) = P.prob E := by
    unfold prob
    rw [add_comm]; exact sum_sdiff hg
  have hbad : P.prob (E \ G) * P.score A penalty L R (E \ G) ≤
      P.prob (E \ G) * P.score A penalty L R E := by
    by_cases hne : (E \ G).Nonempty
    · exact mul_le_mul_of_nonneg_left (hmax _ hne) (P.prob_pos hne).le
    · simp [not_nonempty_iff_eq_empty.mp hne,prob]
  have hgood := P.partial_score A penalty L he hg hL R
  have hrest := P.partial_score A penalty L he (sdiff_subset (s := E) (t := G)) hL R
  have hfull := P.weighted_score A penalty L he R
  have hsplit := sum_sdiff hg (f := fun x => P.p x * P.raw A penalty R E x)
  have hbudget := mul_le_mul_of_nonneg_left hhalf hc
  have hp1 := congrArg (fun z => z * P.score A penalty L R E) hp
  have hp2 := congrArg (fun z => ((Fintype.card I : ℝ)+L)*(z*Real.log (P.prob E))) hp
  apply le_of_mul_le_mul_left _ hpg
  linarith [mul_nonneg hpg.le h0]

end Bourgain.Law
