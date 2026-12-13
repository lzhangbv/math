import Bourgain.Lift
import Bourgain.Duality

/-! Use Theorem B only after the pool has been fixed. A single list covers
all varying first-pair labels in a fiber. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

variable {r : ℕ} {R : Regime r} {Ω T : Type}

structure Slice (R : Regime r) (T : Type) where
  pool : Pool R
  x : T → Freq
  y : T → Freq
  z : T → Fin r → Freq

def piece (s : Slice R T) (u : Ω → Finset T) (w : T → ℝ)
    (a : FiniteCondition r) (i : Ω) : ℝ :=
  ∑ t ∈ u i, if a.form (s.z t) ∈ a.values (s.x t) (s.y t) then w t else 0

def budget (h : TheoremB) (R : Regime r) := Classical.choose (h.finiteCover r R)

/-- Only a one-condition estimate is needed. Individual tuples need not be
assigned to disjoint members of the covering family. -/
theorem TheoremB.union_bound (h : TheoremB) (s : Slice R T) (J : Finset Ω)
    (u : Ω → Finset T) (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (had : ∀ i ∈ J, ∀ t ∈ u i, Admissible s.pool (s.x t) (s.y t) (s.z t))
    (γ : Ω → ℝ) (hg : ∀ i, 0 ≤ γ i)
    {D : ℝ} (hD : 0 ≤ D)
    (hop : ∀ a : FiniteCondition r, ∑ i ∈ J, γ i * piece s u w a i ≤ D) :
    (∑ i ∈ J, γ i * ∑ t ∈ u i, w t) ≤ ((budget h R : ℝ) + 1) * D := by
  obtain ⟨L,hL,hh⟩ := (Classical.choose_spec (h.finiteCover r R)) s.pool
  have hi (i : Ω) (hi : i ∈ J) :
      ∑ t ∈ u i, w t ≤ ∑ a ∈ L, piece s u w a i := by
    unfold piece
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨a,ha,he⟩ := hh _ _ _ (had i hi t ht)
    have hn (b : FiniteCondition r) (_ : b ∈ L) :
        0 ≤ if b.form (s.z t) ∈ b.values (s.x t) (s.y t) then w t else 0 := by
      split
      · exact hw _
      · exact le_rfl
    exact (ite_eq_left he).symm.le.trans (single_le_sum hn ha)
  calc
    _ ≤ ∑ i ∈ J, γ i * ∑ a ∈ L, piece s u w a i :=
      sum_le_sum fun i hj => mul_le_mul_of_nonneg_left (hi i hj) (hg i)
    _ = ∑ a ∈ L, ∑ i ∈ J, γ i * piece s u w a i := by
      simp_rw [Finset.mul_sum]; rw [sum_comm]
    _ ≤ (L.card : ℝ) * D := by
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul L _ D (fun a _ => hop a)
    _ ≤ _ := by
      have hk : (L.card : ℝ) ≤ (budget h R : ℝ) := by exact_mod_cast hL
      exact mul_le_mul_of_nonneg_right (by linarith) hD

end Bourgain
