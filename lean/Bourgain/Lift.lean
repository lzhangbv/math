import Bourgain.PairOperator

/-! Additive relations of the lifted frequencies. No topology on the ambient
complex vector space is used in the finite collision sums. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

def liftPair (a b : ℂ) (x y : Freq) : Freq × ℂ :=
  (x+y, a * plane x + b * plane y)

theorem liftPair_eq_iff {a b : ℂ} (hab : a ≠ b) {x y z w : Freq} :
    liftPair a b x y = liftPair a b z w ↔ x = z ∧ y = w := by
  constructor
  · intro h
    have hs : x+y = z+w := congrArg Prod.fst h
    have ht : a * plane x + b * plane y = a * plane z + b * plane w := congrArg Prod.snd h
    have hu := congrArg plane hs
    rw [map_add, map_add] at hu
    have he : (a-b) * (plane x - plane z) = 0 := by linear_combination ht - b * hu
    have hx := plane_injective (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hab)))
    subst z
    exact ⟨rfl, add_left_cancel hs⟩
  · rintro ⟨rfl,rfl⟩; rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def liftedMoment (a b : ℂ) (k : ℕ) (v : ι → Freq) (u : κ → Freq)
    (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  ∑ x : Fin k → ι, ∑ y : Fin k → κ, ∑ z : Fin k → ι, ∑ w : Fin k → κ,
    if liftPair a b (tupleSum k v x) (tupleSum k u y) =
        liftPair a b (tupleSum k v z) (tupleSum k u w)
    then (tupleProd k f x * tupleProd k g y) * (tupleProd k f z * tupleProd k g w)
    else 0

/-- The exact product factorization in §5 for two distinct slopes. -/
theorem liftedMoment_eq {a b : ℂ} (hab : a ≠ b) (k : ℕ) (v : ι → Freq) (u : κ → Freq)
    (f : ι → ℝ) (g : κ → ℝ) :
    liftedMoment a b k v u f g = energy k v f * energy k u g := by
  unfold energy collisions liftedMoment
  rw [Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [liftPair_eq_iff hab]
  by_cases h : tupleSum k v x = tupleSum k v z <;>
    by_cases h' : tupleSum k u y = tupleSum k u w <;> simp [h,h']
  ring

/-- For each pool, B supplies a *single* list. Both quadratic and higher
collision estimates work for all choices of rows using that same list. -/
theorem TheoremB.with_pair_estimates (h : TheoremB) (r : ℕ) (R : Regime r) :
    ∃ K : ℕ, ∀ P : Pool R, ∃ D : Finset (FiniteCondition r), D.card ≤ K ∧
    (∀ x y z, Admissible P x y z → ∃ a ∈ D, a.form z ∈ a.values x y) ∧
    ∀ a ∈ D, ∀ (ι : Type) [Fintype ι] (v : ι → Freq), OnCircle P.n v →
    (∀ (J : Type) [Fintype J] (γ : J → ℂ) (f g : J → ι → ℝ),
      (∀ j, ∑ i, f j i ^ 2 = 1) → (∀ j, ∑ i, g j i ^ 2 = 1) →
      (∀ i j k, f j i ≠ 0 → f k i ≠ 0 → j = k) →
      pairMass a v (fun p => ∑ j, ‖γ j‖ * f j p.1 * g j p.2) ≤
        2 * delta r * ∑ j, ‖γ j‖ ^ 2) ∧
    ∃ i j, (a.c i : ℂ) ≠ (a.c j : ℂ) ∧ ∀ k (f g : ι → ℝ),
      liftedMoment (a.c i) (a.c j) k v v f g = energy k v f * energy k v g := by
  obtain ⟨K,hK⟩ := h.finiteCover r R
  refine ⟨K, fun P => ?_⟩
  obtain ⟨D,hD,hd⟩ := hK P
  refine ⟨D,hD,hd,fun a _ ι _ v hv => ⟨fun J _ => pair_L2 a hv, ?_⟩⟩
  obtain ⟨i,j,hij⟩ := a.separated
  have hne : (a.c i : ℂ) ≠ (a.c j : ℂ) := fun e => hij (Subtype.ext e)
  exact ⟨i,j,hne,fun k f g => liftedMoment_eq hne k v v f g⟩

end Bourgain
