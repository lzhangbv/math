import Bourgain.Cuts

/-! Exact valuation formulas for the lattice inputs to Theorem B. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Gauss
variable {n p : ℕ} {q : GaussianInt}

theorem factor_eq (hn : 0 < n) (hp : Nat.Prime p) (x y : Circle n) :
    (denominator (point x) (point y)).factorization p = gap x y p := by
  rw [denom_prod hn,Nat.factorization_prod_apply
    (fun i hi => pow_ne_zero _ (Nat.mem_primeFactors.mp hi).1.ne_zero),sum_eq_single p]
  · rw [hp.factorization_pow,Finsupp.single_eq_same]
  · intro b hb hb'
    rw [(Nat.mem_primeFactors.mp hb).1.factorization_pow,Finsupp.single_eq_of_ne hb'.symm]
  · intro h
    have hz := Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from h)
    have ha := level_le hn hp x
    have hb := level_le hn hp y
    rw [hp.factorization_pow,Finsupp.single_eq_same,gap]
    omega

theorem support_level (hn : 0 < n) (hp : Nat.Prime p) (x y : Circle n) :
    p ∈ primeSupport (point x) (point y) ↔ level p x ≠ level p y := by
  have hd : 0 < denominator (point x) (point y) := denominator_pos hn y.property _
  rw [primeSupport,Nat.mem_primeFactors,hp.dvd_iff_one_le_factorization hd.ne',
    factor_eq hn hp, gap]
  exact ⟨fun h => by omega, fun h => ⟨hp,by omega,hd.ne'⟩⟩

theorem image_eq (hn : 0 < n) (x y : Circle n) :
    (tests y x).image pr = primeSupport (point x) (point y) := by
  refine Subset.antisymm ?_ (primes_tests hn y x)
  intro p h
  obtain ⟨b,hb,rfl⟩ := mem_image.mp h
  rw [support_level hn (prime_pr b)]
  intro he
  exact (mem_filter.mp hb).2 (by unfold bit; rw [he])

theorem distance_eq (hn : 0 < n) (x y : Circle n) :
    circleDistance (point x) (point y) =
    (∑ p ∈ n.primeFactors, |(level p x : ℝ) - level p y| * Real.log p) / 2 := by
  rw [circleDistance,denom_prod hn,Nat.cast_prod,Real.log_prod (by
    intro p hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero))]
  refine congrArg (· / (2:ℝ)) (sum_congr rfl fun p _ => ?_)
  rw [Nat.cast_pow,Real.log_pow,gap,Nat.cast_add]
  rcases le_total (level p x) (level p y) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem val_cleared (hn : 0 < n) (hq : Prime q) (x y : Circle n)
    (h : ¬q ∣ (denominator (point x) (point y) : GaussianInt)) :
    multiplicity q (emb (point y)) ≤ multiplicity q (emb (point x)) := by
  let D := denominator (point x) (point y)
  have hd : 0 < D := denominator_pos hn y.property _
  have hnz : (D : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have h0 : multiplicity q (D : GaussianInt) = 0 :=
    Nat.eq_zero_of_not_pos fun h' => h (dvd_of_multiplicity_pos h')
  have hz : cross x y ≠ 0 := mul_ne_zero (nz hn x) (star_ne_zero.mpr (nz hn y))
  have he := val_le hq (mul_ne_zero hnz hz) ((clear hn x y D).mp (dvd_refl _))
  rw [mulval hq hnz hz,h0,cross,mulval hq (nz hn x) (star_ne_zero.mpr (nz hn y))] at he
  have := norm_val hn hq y
  omega

theorem support_iff (hn : 0 < n) (hp : Nat.Prime p) (x y : Circle n) :
    p ∈ primeSupport (point x) (point y) ↔
      ∃ q : GaussianInt, Prime q ∧ q ∣ (p : GaussianInt) ∧
        multiplicity q (emb (point x)) ≠ multiplicity q (emb (point y)) := by
  constructor
  · rw [support_level hn hp,level,level]
    split
    · rename_i hs
      let s := Classical.choice hs
      exact fun h => ⟨s.π,s.prime,by rw [← s.eq];exact dvd_mul_right _ _,h⟩
    · simp
  · rintro ⟨q,hq,hd,hv⟩
    by_contra hh
    let D := denominator (point x) (point y)
    have hD : 0 < D := denominator_pos hn y.property _
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ D from fun h =>
      hh (Nat.mem_primeFactors.mpr ⟨hp,h,hD.ne'⟩))
    have hc' : IsCoprime (p : GaussianInt) (D : GaussianInt) := by
      simpa using hc.isCoprime.map (Int.castRingHom GaussianInt)
    have hq' : ¬ q ∣ (D : GaussianInt) :=
      hq.coprime_iff_not_dvd.mp (hc'.of_isCoprime_of_dvd_left hd)
    have hy : ¬ q ∣ (denominator (point y) (point x) : GaussianInt) := by
      rw [denominator_symm (show radius (point y) = n from y.property) (show radius (point x) = n from x.property)]
      exact hq'
    exact hv (le_antisymm (val_cleared hn hq y x hy) (val_cleared hn hq x y hq'))

end Bourgain.Gauss
