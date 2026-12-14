import DirectedKTV

/-! Check the three chains against a common statement written in finite sums.
The second eigenvalue is the greatest eigenvalue on the mean-zero subspace.
A single integer time must work simultaneously for every initial state. -/
noncomputable section
namespace VerificationKTV
open DirectedMix Q8
open scoped Classical

def Estimates {S : Type} [Fintype S] [DecidableEq S] (n : ℕ) (K : Chain S) : Prop :=
  let N := Fintype.card S
  let eig := fun (a : ℝ) (f : S → ℝ) =>
    0 < ∑ x, f x ^ 2 ∧ ∀ x, (∑ y, K.P x y * f y) = a * f x
  let times := fun ε : ℝ => {t : ℕ | ∀ z : S,
    (∑ x, |law K z t x - 1 / (N : ℝ)|) / 2 ≤ ε}
  (∀ x y, ∃ t, 0 < law K x t y) ∧
  (1 < N → ∃ l₂ : ℝ,
    (∃ f : S → ℝ, ∑ x, f x = 0 ∧ eig l₂ f) ∧
    (∀ a f, eig a f → (∑ x, f x = 0) → a ≤ l₂) ∧
    1 / (40000 * (n : ℝ)^9) ≤ 1 - l₂) ∧
  (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t, IsLeast (times ε) t ∧
    t ≤ ⌈40000 * (n : ℝ)^9 * (Real.log N / 2 + Real.log (1 / ε))⌉₊) ∧
  (∃ t, IsLeast (times (1/4)) t ∧ t ≤ 40000 * n^11) ∧
  (N = 1 → ∀ ε : ℝ, 0 < ε → IsLeast (times ε) 0)

theorem from_conclusion {S : Type} [Fintype S] [DecidableEq S] {n : ℕ} {K : Chain S}
    (h : Rev.Conclusion n K) : Estimates n K := by
  refine ⟨h.irreducible, fun hn => ⟨Rev.second K, (h.spectrum hn).1, (h.spectrum hn).2,
    h.gap_lower hn⟩, fun ε he hu => ⟨_, h.least ε he, h.bound ε he hu⟩,
    ⟨_, h.least (1/4) (by norm_num), h.quarter⟩, ?_⟩
  intro hN ε he
  have ht := h.least ε he
  rw [h.singleton hN ε he] at ht
  exact ht

/-- Theorem 1.1. The transition law includes rejected proposals. -/
theorem checked_directed {n : ℕ} (r c : Fin n → ℕ) :
    Estimates n (Rev.J.chain r c) :=
  from_conclusion (Rev.theorem11 r c)

/-- Corollary 1.2. The larger shore sets the size parameter. -/
theorem checked_bipartite {a b : ℕ} (r : Fin a → ℕ) (c : Fin b → ℕ) :
    Estimates (max a b) (Rev.Swap.chain (Bip.Rectangle.shores r c)) :=
  from_conclusion (Rev.corollary12_bipartite r c)

theorem checked_simple {n : ℕ} (d : Fin n → ℕ) :
    Estimates n (Undir.printed d) :=
  from_conclusion (Rev.corollary12_simple d)

/-- Theorem 2.1. Each ordered pair contributes once per applicable relation. -/
theorem checked_matching {a b : ℕ} (M : Matching a b) (r : Fin a → ℕ) (c : Fin b → ℕ)
    (f : M.Fiber r c → ℝ) :
    let N : ℝ := Fintype.card (M.Fiber r c)
    let n := max (a : ℝ) (b : ℝ)
    let μ := (∑ x, f x) / N
    (∑ x, (f x - μ)^2) / N ≤
      40000 * n^5 * ((∑ x, ∑ y, if Matching.A4 x y then (f x - f y)^2 else 0) / (2*N)) +
      192 * n^3 * ((∑ x, ∑ y, if Matching.A6 x y then (f x - f y)^2 else 0) / (2*N)) :=
  Matching.comparison f

end VerificationKTV
