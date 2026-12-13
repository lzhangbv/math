import Bourgain

/-! Independent checks of the square integral, the differential equation,
and the arithmetic cover. This module is built by Lake and checked by Audit. -/
noncomputable section
namespace Independent

/-- The independent unit-square formulation, including the full lattice circle. -/
theorem checked_square : SquareEstimate := to_square Bourgain.bourgain_integral

example : EigenEstimate := Bourgain.bourgain_eigenfunctions

end Independent

open Finset Filter
open scoped Classical
namespace VerificationB
open OAI.NumberTheory.Transcendence.Arith
open Bourgain.Gauss

abbrev Grid := Fin 2 → ℤ
abbrev Numbers := ↥(algebraicClosure ℚ ℂ)
abbrev Poly := Polynomial (Polynomial Numbers)
def xy (x : Grid) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
def spec (Q : Poly) (t : ℂ) :=
  Q.map (Polynomial.eval₂RingHom (algebraicClosure ℚ ℂ).val.toRingHom t)
def ht (v w : Grid) := height (coord v / coord w)
def occurs (p : ℕ) (v w : Grid) :=
  ∃ q : GaussianInt, Prime q ∧ q ∣ (p : GaussianInt) ∧
    multiplicity q (⟨v 0,v 1⟩ : GaussianInt) ≠ multiplicity q (⟨w 0,w 1⟩ : GaussianInt)

/-- The statement uses the tail length r, so the total length is m = r + 2.
Sequences start at index zero. The bound on the weight of the tail union
is tested on every finite subset outside the specified prime set. -/
def Cover : Prop :=
  ∀ (r : ℕ) (hr : 4 ≤ r) (c C : ℝ), 0 < c → c < C →
  ∀ (A η : ℕ → ℝ), (∀ s, 0 < A s) → (∀ s, 0 < η s) →
  Tendsto η atTop (nhds 0) →
  ∃ K : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ H : ℝ, 1 ≤ H → ∀ S : ℕ → Finset ℕ,
    (∀ s, ∀ p ∈ S s, Nat.Prime p) → (∀ s, ∑ p ∈ S s, Real.log p ≤ A s * H) →
    ∃ D : Finset ((Fin r → Numbers) × Poly), D.card ≤ K ∧
    (∀ d ∈ D, (∃ i j, d.1 i ≠ d.1 j) ∧ 1 ≤ d.2.natDegree ∧
      d.2.natDegree ≤ Nat.choose (2*(r+2)-6) ((r+2)-3) ∧
      ∀ x y : Grid, (((spec d.2 (xy x / xy y)).roots.toFinset).image
        (fun t => -(xy x + xy y) * t)).card ≤ Nat.choose (2*(r+2)-6) ((r+2)-3)) ∧
    ∀ (x y : Grid) (z : Fin r → Grid),
    let w : Fin (r+2) → Grid := Fin.cons x (Fin.cons y z)
    (∀ i, w i 0 ^ 2 + w i 1 ^ 2 = (n : ℤ)) →
    (∑ i, w i) = 0 →
    (∀ U : Finset (Fin (r+2)), U.Nonempty → U ≠ univ → ∑ i ∈ U, w i ≠ 0) →
    (∃ i j, c * H ≤ ht (w i) (w j)) → (∀ i j, ht (w i) (w j) ≤ C * H) →
    (∀ s, ∀ T : Finset ℕ, (∀ p ∈ T, p ∉ S s ∧ Nat.Prime p ∧
       ∃ i, occurs p (z i) (z ⟨0,by omega⟩)) →
       ∑ p ∈ T, Real.log p ≤ η s * H) →
    ∃ d ∈ D, x + y ≠ 0 ∧ (spec d.2 (xy x / xy y)).coeff d.2.natDegree ≠ 0 ∧
      ∃ t : Numbers, (spec d.2 (xy x / xy y)).IsRoot (t : ℂ) ∧
         (∑ i, (d.1 i : ℂ) * xy (z i)) = -(xy x + xy y) * t

theorem xy_alg (x : Grid) : xy x ∈ algebraicClosure ℚ ℂ :=
  add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _)
    (mem_algebraicClosure_iff.mpr (Complex.isIntegral_I ℚ).isAlgebraic))

theorem from_B (hb : Bourgain.TheoremB) : Cover := by
  intro r hr c C hc hc' A η hA hη hlim
  let R : Bourgain.Regime r := ⟨hr,c,C,hc,hc',A,η,hA,hη,hlim⟩
  obtain ⟨K,hK⟩ := hb r R
  refine ⟨K,?_⟩
  intro n hn H hH S hS hW
  let P : Bourgain.Pool R := ⟨n,hn,H,hH,S,hS,hW⟩
  obtain ⟨D,hd,hu⟩ := hK P
  let pair := fun d : Bourgain.PolynomialCondition r => (d.c,d.Q)
  refine ⟨D.image pair,card_image_le.trans hd,?_,?_⟩
  · intro d h
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    have hcap : e.Q.natDegree ≤ Nat.choose (2*(r+2)-6) ((r+2)-3) := by
      rw [show 2*(r+2)-6=2*r-2 by omega,show r+2-3=r-1 by omega]
      exact e.degree_le
    refine ⟨e.separated,e.positive,hcap,fun x y => ?_⟩
    exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans hcap)))
  intro x y z w hw hsum hsub hlo hhi hpay
  have hh (i j) : ht (w i) (w j) = Bourgain.circleDistance (w i) (w j) :=
    height_coord hn (hw i) (hw j)
  have hz (i : Fin r) : Bourgain.radius (z i) = ↑n := by
    have hu : Bourgain.radius (w i.succ.succ) = ↑n := hw _
    simpa [w] using hu
  have had : Bourgain.Admissible P x y z := by
    refine ⟨hw,⟨hsum,hsub⟩,?_,?_,?_⟩
    · obtain ⟨i,j,h⟩ := hlo
      exact ⟨i,j,h.trans_eq (hh i j)⟩
    · exact fun i j => (hh i j).symm.trans_le (hhi i j)
    · intro s
      apply hpay s
      intro p hp
      obtain ⟨hu,hs⟩ := mem_sdiff.mp hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
      have hprime := (Nat.mem_primeFactors.mp hi).1
      exact ⟨hs,hprime,i,(support_iff hn hprime ⟨_,hz i⟩ ⟨_,hz ⟨0,by omega⟩⟩).mp hi⟩
  obtain ⟨d,hd,hne,hreg,t,ht',he⟩ := hu x y z had
  refine ⟨pair d,mem_image_of_mem _ hd,hne,hreg,?_⟩
  have heq : (∑ i, (d.c i : ℂ) * xy (z i)) = -(xy x + xy y) * t := by
    rw [map_add] at he
    exact he
  have hne' : -(xy x + xy y) ≠ 0 := by
    have h := (map_ne_zero_iff _ Bourgain.plane_injective).mpr hne
    rw [map_add] at h
    exact neg_ne_zero.mpr h
  have halg : t ∈ algebraicClosure ℚ ℂ := by
    have hdiv : (∑ i, (d.c i : ℂ) * xy (z i)) / -(xy x + xy y) ∈ algebraicClosure ℚ ℂ :=
      div_mem (sum_mem (fun i _ => mul_mem (d.c i).property (xy_alg _)))
        (neg_mem (add_mem (xy_alg _) (xy_alg _)))
    rw [heq,mul_div_cancel_left₀ _ hne'] at hdiv
    exact hdiv
  exact ⟨⟨t,halg⟩,ht',heq⟩

theorem checked_cover : Cover := from_B Bourgain.theoremB

end VerificationB
