import Bourgain.PlaceCost
noncomputable section
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith
open Filter Function Finset
open scoped Classical
namespace Bourgain.Adelic

variable {F T I : Type} [Field F] [NumberField F] [Fintype T] [Fintype I]

def chooseAt (x : T → F) (v : Place F) := univ.filter fun t => 1 < v.abv (x t)

theorem chosen_sum (x : T → F) (hx : ∀ t, x t ≠ 0) (v : Place F) :
    Real.log (v.abv (∏ t ∈ chooseAt x v, x t)) = ∑ t, gain v (x t) := by
  rw [map_prod,Real.log_prod (fun i _ => (v.abv.pos (hx i)).ne'),chooseAt,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  unfold gain
  split
  · rename_i h; rw [max_eq_left h.le]
  · rename_i h; rw [max_eq_right (not_lt.mp h),Real.log_one]

theorem penalty_finite {A : Type} [Fintype A] (f : A → I → F) (hf : ∀ a j, f a j ≠ 0)
    (sel : Place F → A) : HasFiniteSupport (fun v => penalty v (f (sel v))) := by
  have hu : ∀ᶠ v : Place F in cofinite, ∀ a j, v.abv (f a j) = 1 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => Place.eventually_one (hf a j)
  exact eventually_cofinite.mp (hu.mono fun v hv => ite_eq_left (hv (sel v)))

theorem log_finite {A : Type} [Fintype A] (J : A → F) (sel : Place F → A) :
    HasFiniteSupport (fun v : Place F => Real.log (v.abv (J (sel v)))) := by
  have hu : ∀ᶠ v : Place F in cofinite, ∀ a, Real.log (v.abv (J a)) = 0 :=
    eventually_all.mpr fun a => eventually_cofinite.mpr (Place.hasFiniteSupport_log (J a))
  exact eventually_cofinite.mp (hu.mono fun v hv => hv (sel v))

/-- The 2^N choices of chart pay for N separate heights. At each place
one comparison suffices for the whole system of charts. -/
theorem chart_sum (x : T → F) (hx : ∀ t, x t ≠ 0) (f : Finset T → I → F)
    (hf : ∀ a j, f a j ≠ 0) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (hu : ∀ (v : Place F) (p : Nat.Primes), v.base = some p → p.val ∉ S →
      ∀ a j, v.abv (f a j) = 1) :
    (∑ t, height (x t)) - (∑ p ∈ S, Real.log p) ≤
      ∑ᶠ v : Place F, v.weight * (Real.log (v.abv (∏ t ∈ chooseAt x v, x t)) -
        penalty v (f (chooseAt x v))) := by
  have hh : HasSum (fun v : Place F => ∑ t, v.weight * gain v (x t)) (∑ t, height (x t)) :=
    hasSum_sum (f := fun t (v : Place F) => v.weight * gain v (x t)) (fun t _ => gain_sum (x t))
  have hh' := hh.sub (fee_sum F S hs)
  let J (a : Finset T) := ∏ t ∈ a, x t
  have ht := ((log_finite J (chooseAt x)).sub (penalty_finite f hf (chooseAt x))).mul_right Place.weight
  refine hasSum_le (fun v => ?_) hh' (hasSum_finsum ht)
  simp only [chosen_sum x hx,← mul_sum,← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (fee_bound S v (f (chooseAt x v)) (fun p hv hp => hu v p hv hp _)) _) v.weight_pos.le

variable {ι K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
  {u : Ultrafilter ι} {ev : K → ι → F}

omit [CharZero K] [Algebra.EssFiniteType ℚ K] in
theorem eval_nonzero (he : IsEval (F := fun _ => F) u ev) {x : K} (hx : x ≠ 0) :
    ∀ᶠ i in u, ev x i ≠ 0 := by
  filter_upwards [he.mul x x⁻¹,he.one] with i hi ho
  rw [mul_inv_cancel₀ hx,ho] at hi
  exact left_ne_zero_of_mul (hi.symm.trans_ne one_ne_zero)

omit [NumberField F] [Fintype T] [CharZero K] [Algebra.EssFiniteType ℚ K] in
theorem eval_prod (he : IsEval (F := fun _ => F) u ev) (x : T → K) (a : Finset T) :
    ∀ᶠ i in u, ev (∏ t ∈ a, x t) i = ∏ t ∈ a, ev (x t) i := by
  induction a using Finset.induction_on with
  | empty => simpa using he.one
  | @insert t a ht ih =>
    filter_upwards [he.mul (x t) (∏ s ∈ a, x s),ih] with i hi hv
    rw [prod_insert ht,prod_insert ht,hi,hv]

/-- A fixed ground number field suffices. This bound is uniform in the
specialization index. The prime sets may vary with that index. -/
theorem multi_height (jac : BoundedDegreeJacobianBound)
    (he : IsEval (F := fun _ => F) u ev) {H : ι → ℝ} (hH : Tendsto H u atTop)
    (hb : ∀ x : K, ∃ C, ∀ᶠ i in u, height (ev x i) ≤ C * H i)
    [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (f : Finset T → I → K) (hf : ∀ a j, f a j ≠ 0) (x : T → K) (hx : ∀ t, x t ≠ 0)
    (hdet : ∀ a : Finset T, (∏ t ∈ a, x t) = b.det (fun j => dlog ℚ (f a j)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
      (∀ (v : Place F) (p : Nat.Primes), v.base = some p → p.val ∉ S →
        ∀ a j, v.abv (ev (f a j) i) = 1) →
      (∑ t, height (ev (x t) i)) ≤ (∑ p ∈ S, Real.log p) +
        Real.log |NumberField.discr F| / Module.finrank ℚ F + ε * H i := by
  have h := jac he ⟨Module.finrank ℚ F,fun _ => le_rfl⟩ hH hb b f hf
    (fun a => ∏ t ∈ a, x t) hdet (fun a => prod_ne_zero_iff.mpr fun t _ => hx t) hε
  have hz : ∀ᶠ i in u, ∀ t, ev (x t) i ≠ 0 := eventually_all.mpr fun t => eval_nonzero he (hx t)
  have hz' : ∀ᶠ i in u, ∀ a j, ev (f a j) i ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr fun j => eval_nonzero he (hf a j)
  have hprod : ∀ᶠ i in u, ∀ a : Finset T, ev (∏ t ∈ a, x t) i = ∏ t ∈ a, ev (x t) i :=
    eventually_all.mpr (eval_prod he x)
  filter_upwards [h,hz,hz',hprod] with i hi hzi hf' heq
  intro S hs hu
  specialize hi (chooseAt (fun t => ev (x t) i))
  simp only [heq] at hi
  have hle := (chart_sum (fun t => ev (x t) i) hzi (fun a j => ev (f a j) i) hf' S hs hu).trans hi
  linarith

end Bourgain.Adelic
