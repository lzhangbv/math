import Bourgain.Pair
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Data.Nat.PrimeFin

/-! The two-free-summand cover. The number of tail coordinates is r = m - 2.
The sequence parameter starts at zero (corresponding to s = 1). -/
noncomputable section
open Polynomial Finset Filter
open scoped Classical
namespace Bourgain

abbrev Alg := ↥(algebraicClosure ℚ ℂ)
abbrev Bivariate := Polynomial (Polynomial Alg)

def specialize (Q : Bivariate) (t : ℂ) : Polynomial ℂ :=
  Q.map (eval₂RingHom (algebraicClosure ℚ ℂ).val.toRingHom t)

def regular (Q : Bivariate) (t : ℂ) : Prop :=
  (specialize Q t).coeff Q.natDegree ≠ 0

/-- On a lattice circle this is the common positive denominator of the two
rational coordinates of x/y, computed from x times the conjugate of y. -/
def denominator (x y : Freq) : ℕ :=
  let n := (radius y).natAbs
  let a := x 0 * y 0 + x 1 * y 1
  let b := x 1 * y 0 - x 0 * y 1
  n / Nat.gcd n (Nat.gcd a.natAbs b.natAbs)

/-- The explicit lattice version of the distance in §2. -/
def circleDistance (x y : Freq) : ℝ := Real.log (denominator x y) / 2
def primeSupport (x y : Freq) : Finset ℕ := (denominator x y).primeFactors
def primeWeight (S : Finset ℕ) : ℝ := ∑ p ∈ S, Real.log p

def joinTuple {r : ℕ} (x y : Freq) (z : Fin r → Freq) : Fin (r+2) → Freq :=
  Fin.cons x (Fin.cons y z)

def Nondegenerate {m : ℕ} (u : Fin m → Freq) : Prop :=
  (∑ i, u i) = 0 ∧ ∀ s : Finset (Fin m), s.Nonempty → s ≠ univ → ∑ i ∈ s, u i ≠ 0

structure Regime (r : ℕ) where
  many : 4 ≤ r
  c : ℝ
  C : ℝ
  hc : 0 < c
  hC : c < C
  A : ℕ → ℝ
  η : ℕ → ℝ
  hA : ∀ s, 0 < A s
  hη : ∀ s, 0 < η s
  tendsto : Tendsto η atTop (nhds 0)

structure Pool {r : ℕ} (R : Regime r) where
  n : ℕ
  hn : 1 ≤ n
  H : ℝ
  hH : 1 ≤ H
  S : ℕ → Finset ℕ
  prime : ∀ s p, p ∈ S s → Nat.Prime p
  cost : ∀ s, primeWeight (S s) ≤ R.A s * H

variable {r : ℕ} {R : Regime r}

def Admissible (P : Pool R) (x y : Freq) (z : Fin r → Freq) : Prop :=
  let u := joinTuple x y z
  (∀ i, radius (u i) = P.n) ∧ Nondegenerate u ∧
  (∃ i j, R.c * P.H ≤ circleDistance (u i) (u j)) ∧
  (∀ i j, circleDistance (u i) (u j) ≤ R.C * P.H) ∧
  ∀ s, primeWeight ((univ.biUnion fun i => primeSupport (z i) (z ⟨0, by have := R.many; omega⟩))
    \ P.S s) ≤ R.η s * P.H

def delta (r : ℕ) := Nat.choose (2*r-2) (r-1)

structure Direction (r : ℕ) where
  c : Fin r → Alg
  separated : ∃ i j, c i ≠ c j

def Direction.form (d : Direction r) (z : Fin r → Freq) : ℂ :=
  ∑ i, (d.c i : ℂ) * plane (z i)

structure PolynomialCondition (r : ℕ) extends Direction r where
  Q : Bivariate
  positive : 1 ≤ Q.natDegree
  degree_le : Q.natDegree ≤ delta r

def PolynomialCondition.Hits (d : PolynomialCondition r) (x y : Freq) (z : Fin r → Freq) : Prop :=
  x+y ≠ 0 ∧ regular d.Q (plane x / plane y) ∧
  ∃ t : ℂ, (specialize d.Q (plane x / plane y)).IsRoot t ∧ d.form z = -plane (x+y) * t

/-- Theorem B, with the lattice denominator formula for the height and support.
The same finite family works for all tuples in the pool. -/
def TheoremB : Prop :=
  ∀ (r : ℕ) (R : Regime r), ∃ K : ℕ, ∀ P : Pool R,
    ∃ d : Finset (PolynomialCondition r), d.card ≤ K ∧
      ∀ x y z, Admissible P x y z → ∃ a ∈ d, a.Hits x y z

structure FiniteCondition (r : ℕ) extends Direction r where
  values : Freq → Freq → Finset ℂ
  cap : ∀ x y, (values x y).card ≤ delta r
  vanish : ∀ x y, x+y = 0 → values x y = ∅

def PolynomialCondition.finite (d : PolynomialCondition r) : FiniteCondition r where
  toDirection := d.toDirection
  values x y := if x+y ≠ 0 ∧ regular d.Q (plane x / plane y) then
      (specialize d.Q (plane x / plane y)).roots.toFinset.image (fun t => -plane (x+y) * t)
    else ∅
  cap x y := by
    split
    · exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (natDegree_map_le.trans d.degree_le)))
    · simp
  vanish x y h := by simp [h]

theorem PolynomialCondition.mem_finite {d : PolynomialCondition r} {x y : Freq} {z : Fin r → Freq}
    (h : d.Hits x y z) : d.form z ∈ d.finite.values x y := by
  obtain ⟨hs,hr,t,ht,he⟩ := h
  have hq : specialize d.Q (plane x / plane y) ≠ 0 := by
    intro e
    apply hr
    rw [e, coeff_zero]
  simp only [finite, ite_eq_left (And.intro hs hr), mem_image]
  exact ⟨t, Multiset.mem_toFinset.mpr ((mem_roots hq).mpr ht), he.symm⟩

def FiniteCover : Prop :=
  ∀ (r : ℕ) (R : Regime r), ∃ K : ℕ, ∀ P : Pool R,
    ∃ d : Finset (FiniteCondition r), d.card ≤ K ∧ ∀ x y z, Admissible P x y z →
      ∃ a ∈ d, a.form z ∈ a.values x y

theorem TheoremB.finiteCover (h : TheoremB) : FiniteCover := by
  intro r R
  obtain ⟨K,hK⟩ := h r R
  refine ⟨K, fun P => ?_⟩
  obtain ⟨d,hd,hit⟩ := hK P
  refine ⟨d.image PolynomialCondition.finite, card_image_le.trans hd, fun x y z hz => ?_⟩
  obtain ⟨a,ha,hh⟩ := hit x y z hz
  exact ⟨a.finite, mem_image_of_mem _ ha, PolynomialCondition.mem_finite hh⟩

end Bourgain
