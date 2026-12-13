import Bourgain.Extremizer

noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {ι : Type} [Fintype ι] {n : ℕ} {v : ι → Freq}

theorem symmetric_envelope {κ : Type} [Fintype κ] (e : ι → κ) (he : Function.Injective e)
    (σ : κ ≃ κ) (hσ : ∀ x, σ (σ x) = x) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ a : κ → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, a (σ x) = a x) ∧
      (∑ x, a x ^ 2) ≤ 2 * (∑ i, b i ^ 2) ∧ ∀ i, b i ≤ a (e i) := by
  let f := Function.extend e b (fun _ => (0 : ℝ))
  have hf (i : ι) : f (e i) = b i := he.extend_apply b (fun _ => 0) i
  have hz (x : κ) (hx : x ∉ Set.range e) : f x = 0 :=
    Function.extend_apply' (f := e) b (fun _ => 0) x hx
  have hn (x : κ) : 0 ≤ f x := by
    by_cases h : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [hf]; exact hb _
    · rw [hz x h]
  have hs : ∑ i, b i ^ 2 = ∑ x, f x ^ 2 := Fintype.sum_of_injective e he _ _
    (fun x hx => by simp [hz x hx]) (fun i => by rw [hf])
  let a (x : κ) := max (f x) (f (σ x))
  have ha (x : κ) : 0 ≤ a x := (hn x).trans (le_max_left _ _)
  refine ⟨a, ha, fun x => by unfold a; rw [hσ,max_comm], ?_, fun i => ?_⟩
  · have hsum : ∑ x, f (σ x) ^ 2 = ∑ x, f x ^ 2 := Fintype.sum_equiv σ _ _ (fun _ => rfl)
    calc
      _ ≤ ∑ x, (f x ^ 2 + f (σ x) ^ 2) := by
        refine sum_le_sum fun x _ => ?_
        unfold a
        rcases le_total (f x) (f (σ x)) with h|h
        · rw [max_eq_right h]
          exact le_add_of_nonneg_left (sq_nonneg _)
        · rw [max_eq_left h]
          exact le_add_of_nonneg_right (sq_nonneg _)
      _ = _ := by rw [sum_add_distrib, hsum, hs, two_mul]
  · exact (hf i).symm.le.trans (le_max_left _ _)

/-- Extend by zero to the complete lattice circle and dominate by the even envelope. -/
theorem even_envelope (k : ℕ) (hv : OnCircle n v) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    ∃ a : Circle n → ℝ, (∀ x, 0 ≤ a x) ∧ (∀ x, a (flip n x) = a x) ∧
      (∑ x, a x ^ 2) ≤ 2 * (∑ i, b i ^ 2) ∧ energy k v b ≤ energy k point a := by
  let e (i : ι) : Circle n := ⟨v i, hv.eq_radius i⟩
  have he : Function.Injective e := fun _ _ h => hv.injective (congrArg point h)
  obtain ⟨a,ha,hs,hu,hb'⟩ := symmetric_envelope e he (flip n) flip_flip b hb
  exact ⟨a, ha, hs, hu, energy_embed k (v := v) (u := point) e he (fun _ => rfl) hb ha hb'⟩

def ExtremalBound (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Circle n → ℝ, Extremal k a →
    energy k point a ≤ C ^ (2*k)

theorem ExtremalBound.homogeneous {k : ℕ} (hk : 0 < k)
    {C : ℝ} (h : ∀ a : Circle n → ℝ, Extremal k a → energy k point a ≤ C ^ (2*k))
    (a : Circle n → ℝ) (ha : ∀ x, 0 ≤ a x) (he : ∀ x, a (flip n x) = a x) :
    energy k point a ≤ C ^ (2*k) * (∑ x, a x ^ 2) ^ k := by
  let s := ∑ x, a x ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with h0|hpos
  · have hz (x : Circle n) : a x = 0 := by
      have hq : a x ^ 2 ≤ s := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ x)
      nlinarith
    have hzero : energy k point a = 0 := by
      have he' := energy_scale k point a 0
      simpa [show a = fun _ => 0 from funext hz, zero_pow (by omega : 2*k ≠ 0)] using he'
    rw [hzero, ← show (0 : ℝ) = ∑ x, a x ^ 2 from h0, zero_pow hk.ne', mul_zero]
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrs : r ^ 2 = s := Real.sq_sqrt hs
  let b (x : Circle n) := r⁻¹ * a x
  have hb : b ∈ evenUnit n := by
    refine ⟨fun x => mul_nonneg (inv_nonneg.mpr hr.le) (ha x), fun x => by simp [b, he], ?_⟩
    simp only [b, mul_pow, inv_pow, ← Finset.mul_sum, hrs]
    exact inv_mul_cancel₀ hpos.ne'
  obtain ⟨c,hc,hle⟩ := exists_extremal k hb
  have heq : (fun x => r * b x) = a := by
    ext x
    exact mul_inv_cancel_left₀ hr.ne' _
  calc
    _ = r ^ (2*k) * energy k point b := by rw [← energy_scale, heq]
    _ ≤ r ^ (2*k) * C ^ (2*k) := mul_le_mul_of_nonneg_left (hle.trans (h c hc)) (by positivity)
    _ = _ := by rw [pow_mul r, hrs, mul_comm]

theorem ExtremalBound.energyBound {k : ℕ} (h : ExtremalBound k) (hk : 0 < k) :
    EnergyBound k := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * Real.sqrt 2, by positivity, fun ι _ n v hv b hb => ?_⟩
  obtain ⟨a,ha,he,hs,hen⟩ := even_envelope k hv b hb
  refine hen.trans ((ExtremalBound.homogeneous hk (h n hv.positive) a ha he).trans ?_)
  rw [mul_pow, pow_mul (Real.sqrt 2), Real.sq_sqrt (by norm_num), mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs k) (by positivity)

theorem theoremA_of_extremal_step
    (step : ∀ k : ℕ, 3 ≤ k → (∀ j : ℕ, 2 ≤ j → j < k → EnergyBound j) → ExtremalBound k) :
    TheoremA := by
  exact theoremA_of_induction energyBound_two (fun k hk ih =>
    (step k hk ih).energyBound (by omega))

end Bourgain
