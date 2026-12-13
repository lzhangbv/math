import Bourgain.Ratio
import Bourgain.NoSingleton
import Bourgain.PlaceCost
import Bourgain.PoolTransfer
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
noncomputable section
open Finset NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Gauss
open Adelic
variable {F : Type} [Field F] [NumberField F] {n r : ℕ}

theorem two_free_support (hn : 0 < n) (x y : Circle n) (z : Fin r → Circle n)
    (j : Fin r) (hs : point x + point y + ∑ i, point (z i) = 0) :
    primeSupport (point x) (point y) ⊆ univ.biUnion (fun i =>
      primeSupport (point (z i)) (point (z j))) := by
  intro p hp
  rw [← image_eq hn x y] at hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hp
  have hd : bit b x ≠ bit b y := (mem_filter.mp hb).2
  by_contra hout
  have ht (i : Fin r) : bit b (z i) = bit b (z j) := by
    by_contra h
    refine hout (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
    rw [← image_eq hn]
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hv (u v : Circle n) (he : point u + point v + ∑ i, point (z i) = 0)
      (hu : bit b u ≠ bit b (z j)) (hv : bit b v = bit b (z j)) : False := by
    let w : Fin (r+2) → Circle n := Fin.cons u (Fin.cons v z)
    have hz : ∑ i, point (w i) = 0 := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simpa [w,add_assoc] using he
    obtain ⟨i,hi,hb'⟩ := no_singleton hn w hz (z j) b 0
      (mem_filter.mpr ⟨mem_univ _,hu⟩)
    apply (mem_filter.mp hb').2
    revert hi
    refine Fin.cases (fun h => False.elim (h rfl)) ?_ i
    intro l
    exact Fin.cases (fun _ => hv) (fun t _ => ht t) l
  by_cases hy : bit b y = bit b (z j)
  · exact hv x y hs (fun h => hd (h.trans hy.symm)) hy
  · exact hv y x (by rw [add_comm (point y)];exact hs) hy (by
      by_cases h : bit b y <;> simp_all only [ne_eq,eq_iff_iff] <;> tauto)

variable (φ : GaussianInt →+* F)

omit [NumberField F] in
theorem integral_image (z : GaussianInt) : IsIntegral ℤ (φ z) := by
  have he : (z - (z.re : GaussianInt))^2 = ((-(z.im*z.im) : ℤ) : GaussianInt) := by
    ext <;> simp [sq,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have hi : IsIntegral ℤ (φ (z - (z.re : GaussianInt))) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [← map_pow,he,map_intCast]
    exact isIntegral_intCast _
  rw [map_sub,map_intCast] at hi
  simpa using hi.add (isIntegral_intCast z.re)

def value (x : Circle n) := φ (emb (point x))
def ratio (x y : Circle n) := value φ x / value φ y

theorem value_ne (hn : 0 < n) (x : Circle n) : value φ x ≠ 0 := by
  have h := congrArg φ (emb_norm x)
  rw [map_mul,map_natCast] at h
  exact left_ne_zero_of_mul (h.trans_ne (Nat.cast_ne_zero.mpr hn.ne'))

theorem clear_value (hn : 0 < n) (x y : Circle n) :
    IsIntegral ℤ ((denominator (point x) (point y) : F) * ratio φ x y) := by
  let D := denominator (point x) (point y)
  obtain ⟨w,hw⟩ := (clear hn x y D).mp (dvd_refl _)
  have he : (D : GaussianInt) * emb (point x) = w * emb (point y) := by
    apply mul_right_cancel₀ (star_ne_zero.mpr (nz hn y))
    rw [mul_assoc,mul_assoc,emb_norm,mul_comm w]
    exact hw
  have hm := congrArg φ he
  rw [map_mul,map_mul,map_natCast] at hm
  have hu : (D : F) * ratio φ x y = φ w := by
    rw [ratio,← mul_div_assoc,div_eq_iff (value_ne φ hn y)]
    exact hm
  rw [hu]; exact integral_image φ w

theorem fin_le (hn : 0 < n) (x y : Circle n) (v : FinPlace F)
    (hp : v.resPrime.val ∉ primeSupport (point x) (point y)) : v.abv (ratio φ x y) ≤ 1 := by
  let D := denominator (point x) (point y)
  have hd : 0 < D := denominator_pos hn y.property _
  have hv : (D : RingOfIntegers F) ∉ v.asIdeal := by
    rw [v.natCast_mem]
    exact fun h => hp (Nat.mem_primeFactors.mpr ⟨v.resPrime.property,h,hd.ne'⟩)
  have hu : v.abv (D : F) = 1 := by simpa using (v.abv_eq_one_iff _).mpr hv
  have ht := (FinPlace.isIntegral_iff _).mp (clear_value φ hn x y) v
  change v.abv ((D : F)*ratio φ x y) ≤ 1 at ht
  rwa [map_mul,hu,one_mul] at ht

theorem unit_off (hn : 0 < n) (x y : Circle n) :
    UnitOff (primeSupport (point x) (point y)) (ratio φ x y) := by
  intro v p hv hp
  cases v with
  | inf _ => cases hv
  | fin v =>
    change some v.resPrime = some p at hv
    cases Option.some.inj hv
    have hl := fin_le φ hn x y v hp
    have hr := fin_le φ hn y x v (by
      unfold primeSupport
      rw [denominator_symm (show radius (point y) = n from y.property)
        (show radius (point x) = n from x.property)]
      exact hp)
    have hm : v.abv (ratio φ x y) * v.abv (ratio φ y x) = 1 := by
      rw [← map_mul,ratio,ratio,div_mul_div_cancel₀ (value_ne φ hn y),
        div_self (value_ne φ hn x),map_one]
    exact le_antisymm hl (hm.ge.trans
      (mul_le_of_le_one_right (v.abv.nonneg _) hr))

end Bourgain.Gauss
