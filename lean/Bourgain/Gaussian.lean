import Bourgain.Tail
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorization.Basic
open GaussianInt Zsqrtd Finset UniqueFactorizationMonoid
noncomputable section
open scoped Classical
namespace Bourgain.Gauss

def emb : Freq →+ GaussianInt where
  toFun x := ⟨x 0,x 1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {n p D : ℕ} {q z : GaussianInt}

theorem emb_norm (x : Circle n) : emb (point x) * star (emb (point x)) = n := by
  rw [← norm_eq_mul_conj]
  have h : (emb (point x)).norm = n := by
    rw [← x.property]
    change x.val 0 * x.val 0 - (-1)*x.val 1*x.val 1 = _
    unfold radius
    ring
  rw [h,Int.cast_natCast]

theorem nz (hn : 0 < n) (x : Circle n) : emb (point x) ≠ 0 := by
  intro he
  have h := emb_norm x
  rw [he,zero_mul] at h
  exact (Nat.cast_ne_zero.mpr hn.ne') h.symm

theorem cast_dvd (d : ℕ) (z : GaussianInt) :
    (d : GaussianInt) ∣ z ↔ (d : ℤ) ∣ z.re ∧ (d : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w,rfl⟩
    simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩, by ext <;> simp [ha,hb]⟩

theorem cast_nat (d n : ℕ) : (d : GaussianInt) ∣ (n : GaussianInt) ↔ d ∣ n := by
  rw [cast_dvd]
  simp
  exact_mod_cast (Iff.rfl : d ∣ n ↔ d ∣ n)

def cross (x y : Circle n) := emb (point x) * star (emb (point y))

theorem clear (hn : 0 < n) (x y : Circle n) (D : ℕ) :
    denominator (point x) (point y) ∣ D ↔ (n : GaussianInt) ∣ D * cross x y := by
  rw [denominator_dvd hn (show radius (point y) = n from y.property),cast_dvd]
  simp [cross,emb,Zsqrtd.re_mul,Zsqrtd.im_mul,realCoord,imagCoord,sub_eq_add_neg,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_comm]
  rfl

theorem star_div {a b : GaussianInt} (h : a ∣ b) : star a ∣ star b :=
  map_dvd (starRingEnd GaussianInt) h

theorem mulval (hq : Prime q) {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity q (a*b) = multiplicity q a + multiplicity q b :=
  multiplicity_mul hq (.of_prime_left hq (mul_ne_zero ha hb))

theorem val_le (hq : Prime q) {a b : GaussianInt} (hb : b ≠ 0) (h : a ∣ b) :
    multiplicity q a ≤ multiplicity q b :=
  (FiniteMultiplicity.of_prime_left hq hb).pow_dvd_iff_le_multiplicity.mp
    (dvd_trans (pow_dvd_of_le_multiplicity le_rfl) h)

structure Split (p : ℕ) where
  π : GaussianInt
  prime : Prime π
  cop : IsCoprime π (star π)
  eq : π * star π = p

def splitOf (hp : Nat.Prime p) (hq : Prime q) (hd : q ∣ (p : GaussianInt)) (hc : ¬ q ∣ star q) :
    Split p := by
  have cop := hq.coprime_iff_not_dvd.mpr hc
  refine ⟨q,hq,cop,?_⟩
  have ha := cop.mul_dvd hd (show star q ∣ (p : GaussianInt) by simpa using star_div hd)
  rw [← norm_eq_mul_conj, ← GaussianInt.natCast_natAbs_norm] at ha ⊢
  rw [cast_nat] at ha
  rw [(Nat.dvd_prime hp).mp ha |>.resolve_left (mt norm_eq_one_iff.mp hq.not_isUnit)]

theorem Split.pow_iff (s : Split p) (k : ℕ) (z : GaussianInt) :
    (p : GaussianInt)^k ∣ z ↔ s.π^k ∣ z ∧ s.π^k ∣ star z := by
  have hs : s.π^k ∣ (p : GaussianInt)^k := pow_dvd_pow_of_dvd (s.eq ▸ dvd_mul_right _ _) _
  constructor
  · intro h
    exact ⟨hs.trans h,hs.trans (by simpa using star_div h)⟩
  · rintro ⟨h1,h2⟩
    rw [← s.eq,mul_pow]
    exact s.cop.pow.mul_dvd h1 (by simpa using star_div h2)

theorem Split.natval (s : Split p) (hp : Nat.Prime p) (hn : 0 < n) :
    multiplicity s.π (n : GaussianInt) = n.factorization p := by
  have h (k : ℕ) : k ≤ multiplicity s.π (n : GaussianInt) ↔ k ≤ n.factorization p := by
    rw [← (FiniteMultiplicity.of_prime_left s.prime (Nat.cast_ne_zero.mpr hn.ne')).pow_dvd_iff_le_multiplicity,
      ← hp.pow_dvd_iff_le_factorization hn.ne', ← cast_nat, Nat.cast_pow,s.pow_iff,star_natCast,and_self]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

end Bourgain.Gauss
