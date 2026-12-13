import Bourgain.Cuts

/-! The count variation extends to the exponential distance kernel by
splitting one bit at a time. The diagonal terms stay in the quadratic sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
open Gauss
variable {n k : ℕ} {a : Circle n → ℝ}

def squareSum {I : Type} [Fintype I] (u : I → Circle n) (K : Circle n → Circle n → ℝ) :=
  ∑ i, ∑ j, K (u i) (u j)

def avgSquare (a : Circle n → ℝ) (K : Circle n → Circle n → ℝ) :=
  ∑ x, ∑ y, a x ^ 2 * a y ^ 2 * K x y

def defect (P : Law ↥(support (k+k) a)) (K : Circle n → Circle n → ℝ) :=
  let m := ((k+k : ℕ) : ℝ)
  (∑ x, P.p x * squareSum x.val K) -
    (2*m*rowMass a (fun x => K x x) + m*(m-2)*avgSquare a K)

theorem combine (P : Law ↥(support (k+k) a)) (K L : Circle n → Circle n → ℝ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hK : defect P K ≤ 0) (hL : defect P L ≤ 0) :
    defect P (fun x y => u*K x y + v*L x y) ≤ 0 := by
  have he : defect P (fun x y => u*K x y + v*L x y) = u * defect P K + v * defect P L := by
    simp only [defect,rowMass,avgSquare,squareSum,mul_add,sum_add_distrib,← mul_assoc,
      mul_right_comm _ u, mul_right_comm _ v, ← mul_sum, ← sum_mul]
    ring
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hu hK) (mul_nonpos_of_nonneg_of_nonpos hv hL)

def mask (f : Circle n → ℝ) (K : Circle n → Circle n → ℝ) (x y : Circle n) :=
  f x * f y * K x y

def block (P : Law ↥(support (k+k) a)) (K : Circle n → Circle n → ℝ) :=
  ∀ f : Circle n → ℝ, (∀ i, f (flip n i) = f i) → (∀ i, f i^2 = f i) →
    defect P (mask f K) ≤ 0

theorem start_block (hk : 0 < k) (ha : Extremal k a) (hp : 0 < energy k point a) :
    block (momentLaw k ha.1 hp) (fun _ _ => 1) := by
  intro f hf hi
  let P := momentLaw k ha.1 hp
  obtain ⟨h1,h2⟩ := ha.count_moments hk hp f hf hi
  have h3 (x : ↥(support (k+k) a)) : squareSum x.val (mask f (fun _ _ => 1)) =
      count f x * (count f x - 1) + count f x := by
    simp only [squareSum,mask,mul_one,← mul_sum,← sum_mul,count]
    ring
  have h4 : avgSquare a (mask f (fun _ _ => 1)) = rowMass a f ^ 2 := by
    simp only [avgSquare,mask,rowMass,sq (∑ i, a i^2*f i),sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h5 : (fun x => mask f (fun _ _ => 1) x x) = f :=
    funext fun x => by rw [mask,mul_one,← sq,hi]
  simp only [defect,h3,mul_add,sum_add_distrib,h4,h5,h1]
  linarith

def factor (b : Cut n) (ρ : ℝ) (x y : Circle n) := if bit b x ≠ bit b y then ρ else 1

theorem block.step {P : Law ↥(support (k+k) a)} {K : Circle n → Circle n → ℝ}
    (h : block P K) (b : Cut n) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    block P (fun x y => factor b ρ x y * K x y) := by
  intro f hf hi
  let g (x : Circle n) := if bit b x then f x else 0
  let l (x : Circle n) := if bit b x then 0 else f x
  have hg := h g (fun i => by simp [g,flip_bit,hf]) (fun i => by unfold g; split <;> simp [hi])
  have hl := h l (fun i => by simp [l,flip_bit,hf]) (fun i => by unfold l; split <;> simp [hi])
  have hh := combine P _ _ ρ (1-ρ) h0 (sub_nonneg.mpr h1) (h f hf hi)
    (combine P _ _ 1 1 zero_le_one zero_le_one hg hl)
  convert hh using 2
  funext x y
  by_cases hx : bit b x <;> by_cases hy : bit b y <;> simp [mask,factor,g,l,hx,hy] <;> ring

def kernel (H : ℝ) (x y : Circle n) :=
  Real.exp (-(2*circleDistance (point x) (point y))/H)

theorem kernel_block (hn : 0 < n) (hk : 0 < k) (ha : Extremal k a)
    (hp : 0 < energy k point a) {H : ℝ} (hH : 0 < H) :
    block (momentLaw k ha.1 hp) (kernel H) := by
  let ρ (b : Cut n) := Real.exp (-Real.log (pr b)/H)
  have h (s : Finset (Cut n)) :
      block (momentLaw k ha.1 hp) (fun x y => ∏ b ∈ s, factor b (ρ b) x y) := by
    induction s using Finset.induction_on with
    | empty => simpa using start_block hk ha hp
    | @insert b s hb ih =>
      simp only [prod_insert hb]
      exact ih.step b (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_nat_nonneg _)) hH.le))
  convert h univ using 1
  funext x y
  rw [kernel,← distance_sum hn,← sum_neg_distrib,sum_div,Real.exp_sum,tests,prod_filter]
  rfl

end Bourgain
