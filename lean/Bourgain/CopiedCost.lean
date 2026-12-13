import Bourgain.CopiedParameters
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r N : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)}
  {B D Y : Type} [Fintype B] [Fintype D] {v : Ultrafilter Y}
  {g : Y → Pool R} {π : Fin N → Y → Obs R}
  {b : B → Pool R → QI} {t : Option D → Obs R → QI} {x y : Obs R → QI}

def Growth (u : Ultrafilter (Obs R)) (x : Obs R → QI) :=
  ∃ C : ℝ, ∀ᶠ w : Obs R in u, height (x w) ≤ C * w.P.H

theorem Small.growth (h : Small u x) : Growth u x := ⟨1,h 1 zero_lt_one⟩

theorem Growth.copy (h : Growth u x)
    (hH : Tendsto (fun i => (g i).H) v atTop)
    (hπ : ∀ j, Tendsto (π j) v u) (he : ∀ᶠ w in v, ∀ j, g w = (π j w).P) (j) :
    cls v (x ∘ π j) ∈ bddHeight hH := by
  obtain ⟨C,hC⟩ := h
  refine mk_mem_bddHeight.mpr ⟨C,?_⟩
  filter_upwards [(hπ j).eventually hC,he] with w hw he'
  rw [he' j];exact hw

theorem pool_map (u : Ultrafilter (Obs R)) :
    Tendsto (Obs.P (R := R)) (u : Filter _) (↑(u.map Obs.P) : Filter _) := le_rfl

omit [Fintype B] [Fintype D] in
theorem growth_rows (hH : Tendsto (fun i => (g i).H) v atTop)
    (hg : Tendsto g v (u.map Obs.P))
    (hπ : ∀ j, Tendsto (π j) v u) (he : ∀ᶠ w in v, ∀ j, g w = (π j w).P)
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ P : Pool R in u.map Obs.P, height (b j P) ≤ C * P.H)
    (ht : ∀ j, Growth u (t j)) (i) : cls v (rows b t g π i) ∈ bddHeight hH := by
  rcases i with (i|⟨j,k⟩)|j
  · obtain ⟨C,hC⟩ := hb i
    exact mk_mem_bddHeight.mpr ⟨C,hg.eventually hC⟩
  · exact (ht (some k)).copy hH hπ he j
  · exact (ht none).copy hH hπ he j

theorem weight_pair (U V : Finset ℕ) :
    primeWeight (U ∪ V) ≤ primeWeight U + primeWeight V := by
  have he : primeWeight (U ∪ V) + primeWeight (U ∩ V) = primeWeight U + primeWeight V :=
    sum_union_inter
  have hh : 0 ≤ primeWeight (U ∩ V) := sum_nonneg fun _ _ => log_nat_nonneg _
  linarith

omit [Fintype B] in
theorem cost_rows {C : ℝ} (s : ℕ)
    (hg : Tendsto g v (u.map Obs.P))
    (hπ : ∀ j, Tendsto (π j) v u) (he : ∀ᶠ w in v, ∀ j, g w = (π j w).P)
    (hb : ∀ᶠ P : Pool R in u.map Obs.P, ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      primeWeight S ≤ C * P.H ∧ ∀ j, UnitOff S (b j P))
    (ht : ∀ j, Paid u (t j)) (hy : Paid u y) :
    ∀ᶠ i in v, ∃ (A : Finset ℕ) (T : Fin N → Finset ℕ),
        (∀ p ∈ A, Nat.Prime p) ∧ (∀ j p, p ∈ T j → Nat.Prime p) ∧
        primeWeight A ≤ (C+1) * (g i).H ∧
        (∀ j, primeWeight (T j \ (g i).S s) ≤ R.η s * (g i).H) ∧
        (∀ k, UnitOff (A ∪ univ.biUnion T) (rows b t g π k i)) ∧
        (∀ j, UnitOff (A ∪ univ.biUnion T) (y (π j i))) := by
  let d := (1 : ℝ) / (N+1 : ℝ)
  have hd : 0 < d := by unfold d;positivity
  have hf : ∀ k : Option (Option D), Paid u (Option.elim k y t) := by
    rintro (_|j)
    · exact hy
    · exact ht j
  have hu := Paid.family hf hd
  filter_upwards [hg.eventually hb,he,eventually_all.mpr (fun j => (hπ j).eventually hu)]
    with i h hp h'
  obtain ⟨S,hS,hs,hus⟩ := h
  choose V hv hw hunit using h'
  let T (j : Fin N) := (π j i).primes
  let A := S ∪ univ.biUnion V
  have hmem (j) : V j ∪ (π j i).primes ⊆ A ∪ univ.biUnion T :=
    union_subset_union ((subset_biUnion_of_mem V (mem_univ j)).trans subset_union_right)
      (subset_biUnion_of_mem T (mem_univ j))
  refine ⟨A,T,?_,fun j => (π j i).primes_prime,?_,?_,?_,
    fun j => (hunit j none).mono (hmem j)⟩
  · intro p h
    rcases mem_union.mp h with h|h
    · exact hS _ h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact hv j p hj
  · refine (weight_pair _ _).trans ?_
    have hw' (j) : primeWeight (V j) ≤ d * (g i).H := by rw [hp j];exact hw j
    have hw'' := (weight_union univ V).trans (sum_le_card_nsmul _ _ _ (fun j _ => hw' j))
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hw''
    have hN : (N : ℝ)*d ≤ 1 := by
      have e : ((N : ℝ)+1)*d = 1 := mul_div_cancel₀ _ (by positivity)
      linarith
    rw [add_mul]
    exact add_le_add hs (hw''.trans (mul_le_mul_of_nonneg_right hN
      (zero_le_one.trans (g i).hH)))
  · intro j
    rw [hp j]
    exact (π j i).primes_cost s
  · rintro ((l|⟨j,k⟩)|j)
    · exact (hus l).mono (subset_union_left.trans subset_union_left)
    · exact (hunit j (some (some k))).mono (hmem j)
    · exact (hunit j (some none)).mono (hmem j)

end Bourgain.Adelic
