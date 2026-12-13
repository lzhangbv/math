import Bourgain.Union
import Bourgain.Restricted
import Bourgain.Closing

/-! The interface between selection (§§3–4) and interpolation (§5).
All inputs to the selection come before the covering number. Neither the
selection construction nor the single-condition estimate is assumed globally. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {r : ℕ} {R : Regime r} {θ B Ksel Kmass : ℝ}

structure Selection {r : ℕ} (R : Regime r) (θ B Ksel Kmass : ℝ) where
  Ω : Type
  X : Type
  Y : Type
  L : Type
  C : Type
  T : Type
  [fo : Fintype Ω]
  [fx : Fintype X]
  [fl : Fintype L]
  P : Law Ω
  d : Ω → X → Y
  hd : Function.Injective d
  row : Fin (r+2) → Finset X
  high : Finset X
  twice : Rank.Twice row
  triple : Rank.Triple row high
  shared : Rank.SharedPairs row high
  edge : (univ \ high).Nonempty
  t : Fin (r+2) → Ω → L
  ν : Fin (r+2) → L → ℝ
  hn : ∀ i l, 0 ≤ ν i l
  hv : ∀ i x, 0 < ν i (t i x)
  hs : ∀ i, ∑ l, ν i l ≤ 1
  Z : ℝ
  cost : ℝ
  ℓ : ℝ
  c : ℝ
  hZ : 0 < Z
  hB : 1 ≤ B
  hcost : 0 ≤ cost
  hℓ : 0 ≤ ℓ
  code : Fin (r+2) → Ω → C
  tax : Fin (r+2) → L → ℝ
  coarse : ∀ i x y, y ∈ Law.atom d (row i) x → t i y = t i x
  refineRow : ∀ i x y, t i y = t i x → code i y = code i x → y ∈ Law.atom d (row i) x
  hcard : ∀ i l, ((Law.refinements (t i) (code i) l).card : ℝ) ≤ Real.exp (tax i l)
  htotal : (∑ i, ∑ x, P.p x * tax i (t i x)) ≤ 2*c*cost
  hsel : (c+1)*cost + 2*ℓ ≤
    sigma θ (univ \ high).card * (∑ i, P.labelEntropy (t i)) + Ksel
  hmass : ((r+2 : ℕ) : ℝ) * Real.log B - ℓ - Kmass ≤ Real.log Z
  u : Ω → Finset T
  w : T → ℝ
  hw : ∀ t, 0 ≤ w t
  positive : ∀ x, 0 < ∑ j ∈ u x, w j
  normalize : ∀ x, Z * P.p x = (∑ j ∈ u x, w j) * ∏ i, Real.sqrt (ν i (t i x))
  slice : X → Ω → Slice R T
  admissible : ∀ e ∈ univ \ high, ∀ y, ∀ i ∈ Law.atom d (univ.erase e) y,
    ∀ j ∈ u i, Admissible (slice e y).pool ((slice e y).x j) ((slice e y).y j) ((slice e y).z j)

attribute [instance] Selection.fo Selection.fx Selection.fl

def pairConstant (r : ℕ) : ℝ := 2 * (delta r : ℝ) + 1

theorem pairConstant_pos (r : ℕ) : 0 < pairConstant r := by unfold pairConstant; positivity

def overhead (r : ℕ) (θ : ℝ) :=
  Real.log (pairConstant r) + (r+2-4*θ)*Real.log 4

def Selection.D (_ : Selection R θ B Ksel Kmass) : ℝ :=
  (4*B)^r * (pairConstant r ^ (2*θ) * (pairConstant r * (4*B)^2) ^ (1-2*θ))

theorem Selection.hD (S : Selection R θ B Ksel Kmass) : 0 < S.D := by
  have ha := pairConstant_pos r
  have hb : 0 < B := zero_lt_one.trans_le S.hB
  unfold D
  positivity

theorem Selection.scale (S : Selection R θ B Ksel Kmass) (ht : 0 < θ) :
    Real.log S.D ≤ (((r+2 : ℕ) : ℝ)-2*θ)*Real.log B + overhead r θ := by
  have ha := pairConstant_pos r
  have hb : 0 < B := zero_lt_one.trans_le S.hB
  unfold D overhead
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow ha, Real.log_rpow (by positivity), Real.log_mul ha.ne' (by positivity),
    Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) hb.ne']
  push_cast
  linarith [mul_nonneg ht.le (Real.log_nonneg S.hB)]

/-- The weighted estimate is included for comparison with §5. -/
def Selection.WeightedEstimate (S : Selection R θ B Ksel Kmass) : Prop :=
  ∀ e ∈ univ \ S.high, ∀ y, ∀ a : FiniteCondition r,
    ∀ γ : S.Ω → ℝ, (∀ x, 0 ≤ γ x) →
    (∑ x ∈ Law.atom S.d (univ.erase e) y, γ x * piece (S.slice e y) S.u S.w a x) ≤
    S.D * (∑ x ∈ Law.atom S.d (univ.erase e) y, γ x ^ testExponent θ) ^ (1-θ/2)

/-- It is sufficient to test subsets of the fiber. Here θ is half of the
interpolation parameter in the paper. The D in the scale bound may be
enlarged to account for the weaker gain. -/
def Selection.SingleEstimate (S : Selection R θ B Ksel Kmass) : Prop :=
  ∀ e ∈ univ \ S.high, ∀ y, ∀ a : FiniteCondition r,
    ∀ J ⊆ Law.atom S.d (univ.erase e) y,
    (∑ x ∈ J, piece (S.slice e y) S.u S.w a x) ≤ S.D * (J.card : ℝ) ^ (1-θ)

/-- Uniform estimate for a selection satisfying only the restricted estimate.
There is one log(2(K+1)) term independent of the cell count. -/
theorem TheoremB.selected_bound (h : TheoremB) (hθ : 0 < θ) (ht : θ ≤ 1)
    (S : Selection R θ B Ksel Kmass) (hop : S.SingleEstimate) :
    2*θ*Real.log B ≤ Ksel + (Real.log (2*((budget h R : ℝ)+1)) + overhead r θ) + Kmass := by
  let D := ((budget h R : ℝ) + 1) * S.D
  have hK : 0 < (budget h R : ℝ) + 1 := by positivity
  have hd : 0 < D := mul_pos hK S.hD
  have hl : Real.log (2*D) ≤ (((r+2 : ℕ) : ℝ)-2*θ)*Real.log B +
      (Real.log (2*((budget h R : ℝ)+1)) + overhead r θ) := by
    unfold D
    rw [← mul_assoc, Real.log_mul (by positivity) S.hD.ne']
    linarith [S.scale hθ]
  refine S.P.close S.d S.hd S.row S.high S.twice S.triple S.shared S.edge S.t S.ν
    S.hn S.hv S.hs S.hZ (show 0 < 2*D by positivity) hθ S.hcost S.hℓ S.code S.tax S.coarse
    S.refineRow S.hcard S.htotal S.hsel S.hmass hl ?_
  intro e he
  refine ⟨fun x => ∑ j ∈ S.u x, S.w j, S.positive, S.normalize, ?_⟩
  intro y
  refine restricted_duality hd hθ ht _ (fun i => (S.positive i).le) _ ?_
  intro J hJ
  have hn : 0 ≤ S.D * (J.card : ℝ) ^ (1-θ) :=
    mul_nonneg S.hD.le (Real.rpow_nonneg (by positivity) _)
  have hb := h.union_bound (S.slice e y) J S.u S.w S.hw
    (fun i hi => S.admissible e he y i (hJ hi)) (fun _ => 1) (fun _ => zero_le_one)
    hn (fun a => by simpa only [one_mul] using hop e he y a J hJ)
  simpa only [one_mul, D, mul_assoc] using hb

end Bourgain
