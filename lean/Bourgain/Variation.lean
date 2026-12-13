import Bourgain.ZeroSum

/-! First and second variation, in the form averaged over ordered coordinates.
This form controls the first two factorial moments of the number outside a ball. -/
noncomputable section
open Finset Filter Topology
namespace Bourgain

theorem expand_product {I : Type} (s : Finset I) (u v : I → ℝ) :
    ∃ C : ℝ → ℝ, Continuous C ∧
    (∀ t : ℝ, (∏ i ∈ s, (1+t*u i+t^2*v i)) = 1+t*(∑ i ∈ s, u i)+t^2*C t) ∧
    2*C 0 = (∑ i ∈ s, u i)^2 - (∑ i ∈ s, u i ^ 2) + 2*(∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C,hC,he,h0⟩ := ih
    refine ⟨fun t => C t * (1+t*u i+t^2*v i) + (∑ j ∈ s, u j)*(u i + t*v i) + v i,
      by fun_prop, ?_, ?_⟩
    · intro t
      rw [prod_insert hi, sum_insert hi, he]
      ring
    · rw [sum_insert hi, sum_insert hi, sum_insert hi]
      linarith

theorem compare_expansions {a b : ℝ} {C D : ℝ → ℝ} (hc : Continuous C) (hd : Continuous D)
    (h : ∀ᶠ t : ℝ in 𝓝 0, 1+t*a+t^2*C t ≤ 1+t*b+t^2*D t) :
    a = b ∧ C 0 ≤ D 0 := by
  let g (t : ℝ) := a-b+t*(C t-D t)
  have hg : Continuous g := by unfold g; fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, t * g t ≤ 0 := h.mono fun t ht => by unfold g; linarith
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hn : ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 := self_mem_nhdsWithin
  have h1 : g 0 ≤ 0 := by
    apply le_of_tendsto (hg.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [hp, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact nonpos_of_mul_nonpos_right ht' ht
  have h2 : 0 ≤ g 0 := by
    apply ge_of_tendsto (hg.continuousWithinAt (s := Set.Iio 0) (x := 0))
    filter_upwards [hn, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
    exact nonneg_of_mul_nonpos_right ht' ht
  have hab : a = b := by simpa [g,sub_eq_zero] using le_antisymm h1 h2
  refine ⟨hab,sub_nonpos.mp ?_⟩
  apply le_of_tendsto ((hc.sub hd).continuousWithinAt (s := Set.Ioi 0) (x := 0))
  filter_upwards [hp, he.filter_mono nhdsWithin_le_nhds] with t ht ht'
  have h3 := nonpos_of_mul_nonpos_right ht' ht
  simp only [g,hab,sub_self,zero_add] at h3
  exact nonpos_of_mul_nonpos_right h3 ht

variable {Ω : Type} [Fintype Ω]

/-- Extract the first two coefficients of the comparison without dividing by
an individual coefficient of the extremizer. -/
theorem Law.variation (P : Law Ω) (k : ℕ) (f : Ω → Fin (k+k) → ℝ) (u v : ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0,
      (∑ x, P.p x * ∏ i, (1+t*f x i)) ≤ (1 + t*(2*u) + t^2*v)^k) :
    (∑ x, P.p x * ∑ i, f x i) = (k+k : ℕ)*u ∧
    (∑ x, P.p x * ((∑ i, f x i)^2 - ∑ i, f x i ^ 2)) ≤
      (k+k : ℕ)*v + ((k+k : ℕ) : ℝ)*(((k+k : ℕ) : ℝ)-2)*u^2 := by
  choose C hc he h0 using fun x => expand_product univ (f x) (fun _ => 0)
  obtain ⟨D,hd,hD,hd0⟩ := expand_product univ (fun _ : Fin k => 2*u) (fun _ => v)
  simp only [mul_zero, add_zero, sum_const_zero] at he h0
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hD hd0
  let A (t : ℝ) := ∑ x, P.p x * C x t
  have hA : Continuous A :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (hc x)
  have hx : ∀ᶠ t : ℝ in 𝓝 0,
      1+t*(∑ x, P.p x * ∑ i, f x i) + t^2*A t ≤ 1+t*(k*(2*u)) + t^2*D t := by
    filter_upwards [hp] with t ht
    rw [← hD]
    apply le_of_eq_of_le _ ht
    simp_rw [he, mul_add, mul_one, sum_add_distrib, P.total]
    unfold A
    simp only [Finset.mul_sum, mul_left_comm]
  obtain ⟨ha,hb⟩ := compare_expansions hA hd hx
  constructor
  · push_cast
    linarith
  · have hh : (∑ x, P.p x * ((∑ i, f x i)^2 - ∑ i, f x i ^ 2)) = 2 * A 0 := by
      unfold A
      rw [Finset.mul_sum]
      exact sum_congr rfl fun x _ => by rw [← h0 x]; ring
    push_cast
    linarith

variable {n k : ℕ} {a : Circle n → ℝ}

def rowMass (a f : Circle n → ℝ) := ∑ i, a i ^ 2 * f i

def count (f : Circle n → ℝ) (x : ↥(support (k+k) a)) : ℝ := ∑ i, f (x.val i)

theorem Extremal.count_moments (hk : 0 < k) (h : Extremal k a)
    (hpos : 0 < energy k point a) (f : Circle n → ℝ)
    (hf : ∀ i, f (flip n i) = f i) (hi : ∀ i, f i ^ 2 = f i) :
    let P := momentLaw k h.1 hpos
    let m := ((k+k : ℕ) : ℝ)
    (∑ x, P.p x * count f x) = m * rowMass a f ∧
    (∑ x, P.p x * (count f x * (count f x - 1))) ≤
      m * rowMass a f + m * (m-2) * rowMass a f ^ 2 := by
  let g (t : ℝ) (i : Circle n) := 1 + t * f i
  have hg : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ g t i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun t => g t i) := by unfold g; fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds
      (show 0 < g 0 i by simp [g]))).mono fun _ h => h.le
  have hs (t : ℝ) : (∑ i, (a i * g t i)^2) = 1 + t*(2*rowMass a f) + t^2*rowMass a f := by
    calc
      _ = ∑ i, (a i ^ 2 + t*(2*(a i ^ 2 * f i)) + t^2*(a i ^ 2 * f i)) := by
        refine sum_congr rfl fun i _ => ?_
        unfold g
        rw [mul_pow,add_sq,mul_pow,hi]
        ring
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, h.1.2.2, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  let P := momentLaw k h.1 hpos
  have hv := P.variation k (fun x i => f (x.val i)) (rowMass a f) (rowMass a f)
    (by
      filter_upwards [hg] with t ht
      rw [← hs t]
      exact h.perturb hk hpos (g t) ht (fun i => by simp [g,hf]))
  refine ⟨hv.1, le_of_eq_of_le ?_ hv.2⟩
  refine sum_congr rfl fun x _ => ?_
  simp only [count, hi]
  ring

/-- Iteration bound for the outside mass. The input hrec is the geometric
statement that a far point requires at least three outside points, except on
the error event. The error is charged with its original probability. -/
theorem Extremal.tail_step (hk : 0 < k) (h : Extremal k a)
    (hpos : 0 < energy k point a) (f g : Circle n → ℝ)
    (hf : ∀ i, f (flip n i) = f i) (hi : ∀ i, f i ^ 2 = f i)
    (hg : ∀ i, g (flip n i) = g i) (hj : ∀ i, g i ^ 2 = g i)
    (err : ↥(support (k+k) a) → ℝ)
    (hrec : ∀ x : ↥(support (k+k) a),
      count g x ≤ count f x * (count f x - 1) / 2 + ((k+k : ℕ) : ℝ) * err x) :
    rowMass a g ≤ rowMass a f / 2 + (((k+k : ℕ) : ℝ)-2)/2 * rowMass a f ^ 2 +
      ∑ x, (momentLaw k h.1 hpos).p x * err x := by
  let P := momentLaw k h.1 hpos
  let m := ((k+k : ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  have he : (∑ x, P.p x * count g x) ≤
      (∑ x, P.p x * (count f x * (count f x - 1))) / 2 + m * ∑ x, P.p x * err x := by
    rw [sum_div, Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact (mul_le_mul_of_nonneg_left (hrec x) (P.pos x).le).trans_eq (by unfold m; ring)
  have ha := (h.count_moments hk hpos g hg hj).1
  have hb := (h.count_moments hk hpos f hf hi).2
  apply le_of_mul_le_mul_left _ hm
  unfold m P at *
  linarith

end Bourgain
