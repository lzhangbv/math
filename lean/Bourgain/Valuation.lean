import Bourgain.Gaussian

noncomputable section
open Finset UniqueFactorizationMonoid
open scoped Classical
namespace Bourgain.Gauss
variable {n p D : ℕ} {q z : GaussianInt}

theorem star_val (hq : Prime q) (h : q ∣ star q) (hz : z ≠ 0) :
    multiplicity q z = multiplicity q (star z) := by
  have aux {w : GaussianInt} (hw : w ≠ 0) :
      multiplicity q w ≤ multiplicity q (star w) := by
    apply (FiniteMultiplicity.of_prime_left hq (star_ne_zero.mpr hw)).pow_dvd_iff_le_multiplicity.mp
    refine (pow_dvd_pow_of_dvd h _).trans ?_
    simpa using star_div (pow_dvd_of_le_multiplicity (le_refl (multiplicity q w)))
  exact le_antisymm (aux hz) (by simpa using aux (star_ne_zero.mpr hz))

theorem norm_val (hn : 0 < n) (hq : Prime q) (x : Circle n) :
    multiplicity q (emb (point x)) + multiplicity q (star (emb (point x))) =
      multiplicity q (n : GaussianInt) := by
  rw [← mulval hq (nz hn x) (star_ne_zero.mpr (nz hn x)),emb_norm]

theorem nonsplit (hn : 0 < n) (hp : Nat.Prime p) (hs : ¬Nonempty (Split p)) (x y : Circle n) :
    (p : GaussianInt)^n.factorization p ∣ cross x y := by
  have h0 : (p : GaussianInt)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine (dvd_iff_emultiplicity_le h0).mpr fun q hq => ?_
  by_cases hd : q ∣ (p : GaussianInt)^n.factorization p
  · have hh : q ∣ star q := by
      by_contra he
      exact hs ⟨splitOf hp hq (hq.dvd_of_dvd_pow hd) he⟩
    have h1 := norm_val hn hq x
    have h2 := norm_val hn hq y
    rw [← star_val hq hh (nz hn x)] at h1
    rw [← star_val hq hh (nz hn y)] at h2
    have hz : cross x y ≠ 0 := mul_ne_zero (nz hn x) (star_ne_zero.mpr (nz hn y))
    rw [(FiniteMultiplicity.of_prime_left hq h0).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left hq hz).emultiplicity_eq_multiplicity,Nat.cast_le,
      cross,mulval hq (nz hn x) (star_ne_zero.mpr (nz hn y)),← star_val hq hh (nz hn y)]
    have h3 := val_le hq (Nat.cast_ne_zero.mpr hn.ne')
      (show (p : GaussianInt)^n.factorization p ∣ (n : GaussianInt) by
        rw [← Nat.cast_pow,cast_nat]
        exact (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)
    omega
  · exact le_trans (not_lt.mp (mt dvd_iff_emultiplicity_pos.mp hd)) zero_le

def level (p : ℕ) (x : Circle n) : ℕ :=
  if h : Nonempty (Split p) then multiplicity (Classical.choice h).π (emb (point x)) else 0

def gap (x y : Circle n) (p : ℕ) := level p x - level p y + (level p y - level p x)

theorem local_iff (hn : 0 < n) (hp : Nat.Prime p) (hD : 0 < D) (x y : Circle n) :
    (p : GaussianInt)^n.factorization p ∣ D * cross x y ↔ gap x y p ≤ D.factorization p := by
  by_cases hs : Nonempty (Split p)
  · let s := Classical.choice hs
    have test (x y : Circle n) :
        s.π^n.factorization p ∣ D * cross x y ↔
          level p y ≤ D.factorization p + level p x := by
      have hx := norm_val hn s.prime y
      rw [s.natval hp hn] at hx
      have hd : (D : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have hz : cross x y ≠ 0 := mul_ne_zero (nz hn x) (star_ne_zero.mpr (nz hn y))
      rw [(FiniteMultiplicity.of_prime_left s.prime (mul_ne_zero hd hz)).pow_dvd_iff_le_multiplicity,
        mulval s.prime hd hz,s.natval hp hD,cross,mulval s.prime (nz hn x) (star_ne_zero.mpr (nz hn y))]
      simp only [level,dite_eq_left hs]
      unfold s at *
      omega
    have he : star ((D : GaussianInt) * cross x y) = D * cross y x := by
      simp [cross,star_mul,mul_comm]
    rw [s.pow_iff, he,test,test,gap]
    omega
  · simp only [gap,level,dite_eq_right hs]
    exact iff_of_true (dvd_mul_of_dvd_right (nonsplit hn hp hs x y) _) (by simp)

theorem clear_iff (hn : 0 < n) (hD : 0 < D) (x y : Circle n) :
    denominator (point x) (point y) ∣ D ↔
      ∀ p ∈ n.primeFactors, gap x y p ≤ D.factorization p := by
  rw [clear hn]
  constructor
  · intro h p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    rw [← local_iff hn hpr hD,← Nat.cast_pow]
    exact (Nat.cast_dvd_cast ((hpr.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans h
  · intro h
    rw [cast_dvd]
    have aux (b : ℤ) (hb : ∀ p ∈ n.primeFactors, (p : ℤ)^n.factorization p ∣ b) :
        (n : ℤ) ∣ b := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      by_cases hz : b.natAbs = 0
      · rw [hz]; exact dvd_zero _
      refine (Nat.factorization_le_iff_dvd hn.ne' hz).mp ?_
      intro p
      by_cases hp : p ∈ n.primeFactors
      · apply ((Nat.mem_primeFactors.mp hp).1.pow_dvd_iff_le_factorization hz).mp
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (hb p hp)
      · have h0 := Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from hp)
        exact h0.le.trans (Nat.zero_le _)
    have ha (p : ℕ) (hp : p ∈ n.primeFactors) :=
      (local_iff hn (Nat.mem_primeFactors.mp hp).1 hD x y).mpr (h p hp)
    simp only [← Nat.cast_pow,cast_dvd] at ha
    exact ⟨aux _ (fun p hp => by simpa using (ha p hp).1),
      aux _ (fun p hp => by simpa using (ha p hp).2)⟩

end Bourgain.Gauss
