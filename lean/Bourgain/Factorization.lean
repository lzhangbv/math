import Bourgain.Ratio

/-! The Gaussian product expansion on one circle. A common factor absorbs
every nonsplit prime, including the ramified prime above two. -/
noncomputable section
open Finset UniqueFactorizationMonoid
open scoped Classical
namespace Bourgain.Gauss
variable {n p : ℕ}

def component (x : Circle n) (p : ℕ) : GaussianInt :=
  if h : Nonempty (Split p) then
    let s := Classical.choice h
    s.π ^ level p x * star s.π ^ (n.factorization p - level p x)
  else 1

def moving (x : Circle n) := ∏ p ∈ n.primeFactors, component x p

theorem component_dvd (hn : 0 < n) (hp : Nat.Prime p) (x : Circle n) :
    component x p ∣ emb (point x) := by
  unfold component
  split
  · rename_i hs
    let s := Classical.choice hs
    have he := norm_val hn s.prime x
    rw [s.natval hp hn] at he
    have h0 : level p x = multiplicity s.π (emb (point x)) := dite_eq_left hs
    have h1 : n.factorization p - level p x = multiplicity s.π (star (emb (point x))) := by
      omega
    refine s.cop.pow.mul_dvd ?_ ?_
    · rw [h0]; exact pow_dvd_of_le_multiplicity le_rfl
    · rw [h1]
      simpa using star_div (pow_dvd_of_le_multiplicity
        (le_refl (multiplicity s.π (star (emb (point x))))))
  · exact one_dvd _

theorem component_norm (hn : 0 < n) (hp : Nat.Prime p) (x : Circle n) :
    component x p * star (component x p) =
      if Nonempty (Split p) then (p : GaussianInt) ^ n.factorization p else 1 := by
  unfold component
  split
  · rename_i hs
    let s := Classical.choice hs
    have he : level p x + (n.factorization p - level p x) = n.factorization p :=
      Nat.add_sub_of_le (level_le hn hp x)
    simp only [star_mul,star_pow,star_star]
    rw [← s.eq]
    conv_rhs => rw [← he,pow_add,mul_pow,mul_pow]
    unfold s
    ring
  · simp

theorem component_le (hn : 0 < n) (hp : Nat.Prime p) (x : Circle n) :
    component x p ∣ (p : GaussianInt) ^ n.factorization p := by
  by_cases hs : Nonempty (Split p)
  · have he := component_norm hn hp x
    rw [ite_eq_left hs] at he
    exact ⟨_,he.symm⟩
  · simp [component,hs]

theorem moving_dvd (hn : 0 < n) (x : Circle n) : moving x ∣ emb (point x) := by
  refine prod_dvd_of_coprime ?_ (fun p hp => component_dvd hn (Nat.mem_primeFactors.mp hp).1 x)
  intro p hp q hq hpq
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hqq := (Nat.mem_primeFactors.mp hq).1
  have hc : IsCoprime (p : GaussianInt) (q : GaussianInt) := by
    simpa using ((Nat.coprime_primes hpp hqq).mpr hpq).isCoprime.map (Int.castRingHom GaussianInt)
  exact (hc.pow.of_isCoprime_of_dvd_left (component_le hn hpp x)).of_isCoprime_of_dvd_right
    (component_le hn hqq x)

def fixedNorm (n : ℕ) : GaussianInt :=
  ∏ p ∈ n.primeFactors with ¬ Nonempty (Split p), (p : GaussianInt) ^ n.factorization p

theorem norm_partition (hn : 0 < n) (x : Circle n) :
    moving x * star (moving x) * fixedNorm n = n := by
  rw [moving,star_prod,← prod_mul_distrib]
  let f (p : ℕ) := (p : GaussianInt) ^ n.factorization p
  have he : (∏ p ∈ n.primeFactors, component x p * star (component x p)) =
      ∏ p ∈ n.primeFactors with Nonempty (Split p), f p := by
    rw [prod_filter]
    exact prod_congr rfl fun p hp => component_norm hn (Nat.mem_primeFactors.mp hp).1 x
  rw [he,fixedNorm,prod_filter_mul_prod_filter_not _ _ f]
  simpa only [Nat.cast_prod,Nat.cast_pow,f] using congrArg (Nat.cast : ℕ → GaussianInt)
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm

theorem residual (hn : 0 < n) (x : Circle n) :
    ∃ c : GaussianInt, emb (point x) = c * moving x ∧ c * star c = fixedNorm n ∧ c ≠ 0 := by
  obtain ⟨c,hc⟩ := moving_dvd hn x
  have hz := nz hn x
  rw [hc] at hz
  obtain ⟨hm,hc'⟩ := mul_ne_zero_iff.mp hz
  refine ⟨c,hc.trans (mul_comm _ _),?_,hc'⟩
  apply mul_left_cancel₀ (mul_ne_zero hm (star_ne_zero.mpr hm))
  rw [norm_partition hn,← emb_norm x,hc,star_mul]
  ring

theorem residual_dvd {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a * star a = fixedNorm n) (h2 : b * star b = fixedNorm n) : a ∣ b := by
  refine (dvd_iff_emultiplicity_le ha).mpr fun q hq => ?_
  by_cases hd : q ∣ a
  · have hv := dvd_mul_of_dvd_left hd (star a)
    rw [h1,fixedNorm] at hv
    obtain ⟨p,hp,hpp⟩ := (hq.dvd_finsetProd_iff _).mp hv
    obtain ⟨hp,hs⟩ := mem_filter.mp hp
    have hh : q ∣ star q := by
      by_contra h
      exact hs ⟨splitOf (Nat.mem_primeFactors.mp hp).1 hq (hq.dvd_of_dvd_pow hpp) h⟩
    have he := congrArg (multiplicity q) (h1.trans h2.symm)
    rw [mulval hq ha (star_ne_zero.mpr ha),mulval hq hb (star_ne_zero.mpr hb),
      ← star_val hq hh ha,← star_val hq hh hb] at he
    rw [(FiniteMultiplicity.of_prime_left hq ha).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hq hb).emultiplicity_eq_multiplicity,Nat.cast_le]
    omega
  · exact le_trans (not_lt.mp (mt dvd_iff_emultiplicity_pos.mp hd)) zero_le

/-- The factor c is chosen once for the entire circle. Only the unit
and the exponents of the conjugate pairs vary with x. -/
theorem circle_factorization (hn : 0 < n) :
    ∃ c : GaussianInt, c ≠ 0 ∧ ∀ x : Circle n, ∃ ε : GaussianIntˣ,
      emb (point x) = ε.val * c * ∏ p ∈ n.primeFactors, component x p := by
  by_cases h : Nonempty (Circle n)
  · obtain ⟨c,_,hc,hc'⟩ := residual hn (Classical.choice h)
    refine ⟨c,hc',fun x => ?_⟩
    obtain ⟨b,hb,hb',hnz⟩ := residual hn x
    obtain ⟨ε,hε⟩ := associated_of_dvd_dvd (residual_dvd hc' hnz hc hb')
      (residual_dvd hnz hc' hb' hc)
    exact ⟨ε,by rw [mul_comm ε.val c,hε];exact hb⟩
  · exact ⟨1,one_ne_zero,fun x => False.elim (h ⟨x⟩)⟩

end Bourgain.Gauss
