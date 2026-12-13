import Bourgain.DifferentialDescent
import Bourgain.Replication
import Bourgain.FiberPower
import Bourgain.HeightSupport
noncomputable section
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith
open Filter Finset Function IntermediateField Module
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {ι F L : Type} [Field F] [NumberField F] [Fintype L] [DecidableEq L]
  {r N : ℕ} {R : Regime r} {u : Ultrafilter ι}

theorem isEval_subfield (K : IntermediateField ℚ (FieldAt u F)) :
    IsEval (F := fun _ => F) u (fun x : K => rep (x : FieldAt u F)) where
  zero := by
    change ∀ᶠ i in u, rep (0 : FieldAt u F) i = 0
    apply (mk_eq_mk (y := (0 : ι → F))).mp
    rw [mk_rep,map_zero]
  one := by
    change ∀ᶠ i in u, rep (1 : FieldAt u F) i = 1
    apply (mk_eq_mk (y := (1 : ι → F))).mp
    rw [mk_rep,map_one]
  add x y := by
    apply (mk_eq_mk (y := rep (x : FieldAt u F) + rep (y : FieldAt u F))).mp
    rw [mk_rep,map_add,mk_rep,mk_rep]
    rfl
  mul x y := by
    apply (mk_eq_mk (y := rep (x : FieldAt u F) * rep (y : FieldAt u F))).mp
    rw [mk_rep,map_mul,mk_rep,mk_rep]
    rfl

def boundedField {H : ι → ℝ} (h : Tendsto H u atTop) (F : Type) [Field F] [NumberField F] :
    IntermediateField ℚ (FieldAt u F) :=
  (bddHeight h).toIntermediateField fun q => by
    exact SubfieldClass.ratCast_mem _ q

/- The arithmetic Jacobian bound applied directly to sequences, with
their actual pointwise exceptional sets. The function field, its basis,
its evaluation and all the determinant values are constructed here. -/
set_option maxHeartbeats 1600000 in
theorem ultra_chart (P : ι → Pool R) (hH : Tendsto (fun i => (P i).H) u atTop)
    (z : L ⊕ Fin N → ι → F) (y x : Fin N → ι → F)
    (hz : ∀ j, cls u (z j) ∈ bddHeight hH) (hy : ∀ j, cls u (y j) ∈ bddHeight hH)
    (hi : AlgebraicIndependent ℚ (fun j => cls u (z j)))
    (hy' : ∀ j, cls u (y j) ≠ 0) (hx : ∀ j, cls u (x j) ≠ 0)
    (hd : ∀ j, ∃ c : L → FieldAt u F, dlog ℚ (cls u (y j)) =
      (∑ l, c l • dlog ℚ (cls u (z (.inl l)))) +
        cls u (x j) • dlog ℚ (cls u (z (.inr j))))
    (s : ℕ) (C δ : ℝ) (hN : C + R.A s + N * R.η s + 2 < N*δ)
    (data : ∀ᶠ i in u, ∃ (B : Finset ℕ) (T : Fin N → Finset ℕ),
        (∀ p ∈ B, Nat.Prime p) ∧ (∀ t p, p ∈ T t → Nat.Prime p) ∧
        primeWeight B ≤ C * (P i).H ∧
        (∀ t, primeWeight (T t \ (P i).S s) ≤ R.η s * (P i).H) ∧
        (∀ j, UnitOff (B ∪ univ.biUnion T) (z j i)) ∧
        (∀ t, UnitOff (B ∪ univ.biUnion T) (y t i))) :
    ∀ᶠ i in u, ∃ t, height (x t i) < δ * (P i).H := by
  let E := FieldAt u F
  let Z := fun j => cls u (z j)
  let Y := fun j => cls u (y j)
  let K := adjoin ℚ (Set.range Z ∪ Set.range Y)
  have : Algebra.EssFiniteType ℚ K := IntermediateField.essFiniteType_iff.mpr
    (fg_adjoin_of_finite ((Set.finite_range Z).union (Set.finite_range Y)))
  have hK : K ≤ boundedField hH F := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · exact hz i
    · exact hy j
  choose c hc using hd
  let A (j : Fin N) : L ⊕ Fin N → E := Sum.elim (c j) fun i =>
    if i = j then cls u (x i) else 0
  have he (j) : ∑ i, A j i • dlog ℚ (Z i) = dlog ℚ (Y j) := by
    rw [Fintype.sum_sum_type]
    simpa [A,Z,Y,ite_smul] using (hc j).symm
  have hs (j) : dlog ℚ (Y j) ∈ Submodule.span E (Set.range (dlog ℚ ∘ Z)) :=
    (Submodule.mem_span_range_iff_exists_fun E).mpr ⟨A j,he j⟩
  obtain ⟨b,W,hw,hw'⟩ := descend_generators Z Y (li_dlog_iff.mpr hi) hs
  let V (j) : K := ⟨Y j,subset_adjoin ℚ _ (Or.inr ⟨j,rfl⟩)⟩
  have hw'' (i) : algebraMap K E (W i) = Z i := hw' i
  have hv (j) : algebraMap K E (V j) = Y j := rfl
  have hc' (j) : ∀ i, algebraMap K E (b.repr (dlog ℚ (V j)) i) = A j i := by
    refine descend_coeff (E := E) (K := K) b W hw (V j) (A j) ?_
    rw [hv,← he j]
    exact sum_congr rfl fun i _ => by rw [hw'']
  let X (j : Fin N) : K := b.repr (dlog ℚ (V j)) (.inr j)
  have hX (j) : algebraMap K E (X j) = cls u (x j) := by
    simpa [A,X] using hc' j (.inr j)
  have hder (i j) : b.repr (dlog ℚ (V j)) (.inr i) = if i = j then X i else 0 := by
    apply (algebraMap K E).injective
    rw [hc',apply_ite (algebraMap K E),hX,map_zero]
    rfl
  have heq (i) : algebraMap K E (W i) ≠ 0 := (hw'' i).trans_ne (hi.ne_zero i)
  have h1 := replication (isEval_subfield K) P hH
    (fun t => (mem_bddHeight (h := hH) (x := (t : FieldAt u F))).mp (hK t.property)) b W hw
    (fun i => fun e => heq i (by rw [e,map_zero])) V X
    (fun i => fun e => hy' i ((hv i).symm.trans (by rw [e,map_zero])))
    (fun i => fun e => hx i ((hX i).symm.trans (by rw [e,map_zero])))
    hder s C δ hN
  have hw₀ : ∀ᶠ i in u, ∀ j, rep (algebraMap K E (W j)) i = z j i :=
    eventually_all.mpr fun j => by rw [hw''];exact eventually_rep_mk u _
  have hv₀ : ∀ᶠ i in u, ∀ j, rep (algebraMap K E (V j)) i = y j i :=
    eventually_all.mpr fun j => eventually_rep_mk u _
  have hx₀ : ∀ᶠ i in u, ∀ j, rep (algebraMap K E (X j)) i = x j i :=
    eventually_all.mpr fun j => by rw [hX];exact eventually_rep_mk u _
  have h2 := h1 (by
    filter_upwards [data,hw₀,hv₀] with i h hh hk
    obtain ⟨B,T,hB,hT,hb,ht,hz₀,hy₀⟩ := h
    exact ⟨B,T,hB,hT,hb,ht,fun j => (hh j).symm ▸ hz₀ j,fun j => (hk j).symm ▸ hy₀ j⟩)
  filter_upwards [h2,hx₀] with i h hh
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by rw [← hh j];exact hj⟩

end Bourgain.Adelic
