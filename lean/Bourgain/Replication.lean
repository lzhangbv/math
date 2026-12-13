import Bourgain.ChartDet
import Bourgain.VojtaInput
import Bourgain.PoolTransfer
noncomputable section
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith
open Filter Function Finset
open scoped Classical
namespace Bourgain.Adelic

variable {F K ι L : Type} [Field F] [NumberField F] [Field K] [CharZero K]
  [Algebra.EssFiniteType ℚ K] [Fintype L] [DecidableEq L]
  {u : Ultrafilter ι} {ev : K → ι → F} {r N : ℕ} {R : Regime r}

theorem total_weight (P : Pool R) (s : ℕ) (base : Finset ℕ) (tail : Fin N → Finset ℕ)
    {C : ℝ} (hb : primeWeight base ≤ C * P.H)
    (ht : ∀ t, primeWeight (tail t \ P.S s) ≤ R.η s * P.H) :
    primeWeight (base ∪ P.S s ∪ univ.biUnion tail) ≤ (C + R.A s + N * R.η s) * P.H := by
  have add (U V : Finset ℕ) : primeWeight (U ∪ V) ≤ primeWeight U + primeWeight V := by
    have he : primeWeight (U ∪ V) + primeWeight (U ∩ V) = primeWeight U + primeWeight V :=
      sum_union_inter
    have hh : 0 ≤ primeWeight (U ∩ V) := sum_nonneg fun _ _ => log_nat_nonneg _
    linarith
  have hs : base ∪ P.S s ∪ univ.biUnion tail ⊆
      base ∪ P.S s ∪ univ.biUnion (fun t => tail t \ P.S s) := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_union_left _ h
    obtain ⟨i,hi,hh⟩ := mem_biUnion.mp h
    by_cases hm : p ∈ P.S s
    · exact mem_union_left _ (mem_union_right _ hm)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hh,hm⟩⟩)
  refine (primeWeight_mono hs).trans ((add _ _).trans ?_)
  have hv := (weight_union univ (fun t => tail t \ P.S s)).trans
    (sum_le_card_nsmul _ _ _ (fun t _ => ht t))
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  linarith [add base (P.S s),P.cost s]

/- For sufficiently many copies one cannot have the same linear lower
bound on every diagonal logarithmic derivative. No component of the common
pool is multiplied by N. -/
set_option maxHeartbeats 800000 in
theorem replication
    (he : IsEval (F := fun _ => F) u ev)
    (P : ι → Pool R) (hH : Tendsto (fun i => (P i).H) u atTop)
    (hb : ∀ x : K, ∃ C, ∀ᶠ i in u, height (ev x i) ≤ C * (P i).H)
    (b : Module.Basis (L ⊕ Fin N) K Ω[K⁄ℚ])
    (z : L ⊕ Fin N → K) (hz : ∀ i, dlog ℚ (z i) = b i) (hz' : ∀ i, z i ≠ 0)
    (y x : Fin N → K) (hy : ∀ t, y t ≠ 0) (hx : ∀ t, x t ≠ 0)
    (hder : ∀ i j, b.repr (dlog ℚ (y j)) (.inr i) = if i = j then x i else 0)
    (s : ℕ) (C δ : ℝ) (hN : C + R.A s + N * R.η s + 2 < N*δ)
    (data : ∀ᶠ i in u, ∃ (B : Finset ℕ) (T : Fin N → Finset ℕ),
        (∀ p ∈ B, Nat.Prime p) ∧ (∀ t p, p ∈ T t → Nat.Prime p) ∧
        primeWeight B ≤ C * (P i).H ∧
        (∀ t, primeWeight (T t \ (P i).S s) ≤ R.η s * (P i).H) ∧
        (∀ j, UnitOff (B ∪ univ.biUnion T) (ev (z j) i)) ∧
        (∀ t, UnitOff (B ∪ univ.biUnion T) (ev (y t) i))) :
    ∀ᶠ i in u, ∃ t, height (ev (x t) i) < δ * (P i).H := by
  have hh := multi_height verifiedJacobian he hH hb b (chart z y) (chart_ne hz' hy)
    x hx (chart_det b z hz y x hder) (show (0:ℝ) < 1 by norm_num)
  let D := Real.log |NumberField.discr F| / (Module.finrank ℚ F : ℝ)
  filter_upwards [hh,data,hH.eventually (eventually_ge_atTop D)] with i hi hd hD
  obtain ⟨B,T,hB,hT,hc,ht,hz0,hy0⟩ := hd
  let S := B ∪ (P i).S s ∪ univ.biUnion T
  have hs (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    rcases mem_union.mp hp with h|h
    · exact (mem_union.mp h).elim (hB _ ) ((P i).prime s _)
    obtain ⟨t,_,hh'⟩ := mem_biUnion.mp h
    exact hT t p hh'
  have hu (v : Place F) (p : Nat.Primes) (hv : v.base = some p) (hp : p.val ∉ S) :
      ∀ a j, v.abv (ev (chart z y a j) i) = 1 := by
    have hp' : p.val ∉ B ∪ univ.biUnion T := by unfold S at hp; grind
    intro a j
    cases j with
    | inl j => exact hz0 _ v p hv hp'
    | inr t =>
      rw [chart]
      split
      · exact hy0 t v p hv hp'
      · exact hz0 _ v p hv hp'
  have ha := hi S hs hu
  have hw : primeWeight S ≤ _ := total_weight (P i) s B T hc ht
  by_contra! h
  have hl := sum_le_sum (s := univ) (fun t _ => h t)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  have hpos : 0 < (P i).H := zero_lt_one.trans_le (P i).hH
  unfold primeWeight at hw
  change D ≤ (P i).H at hD
  unfold D at hD
  linarith [mul_lt_mul_of_pos_right hN hpos]

theorem replication_parameters (R : Regime r) (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ s N : ℕ, C + R.A s + N * R.η s + 2 < N * δ := by
  obtain ⟨s,hs⟩ := (R.tendsto.eventually (gt_mem_nhds hd)).exists
  obtain ⟨N,hN⟩ := exists_nat_gt ((C + R.A s + 2)/(δ-R.η s))
  exact ⟨s,N,by linarith [(div_lt_iff₀ (sub_pos.mpr hs)).mp hN]⟩

end Bourgain.Adelic
