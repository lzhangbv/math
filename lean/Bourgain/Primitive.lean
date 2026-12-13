import Bourgain.RatioSupport
import Mathlib.Algebra.Ring.Int.Parity
noncomputable section
open Finset NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Gauss
open Adelic
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem primitive (hn : 0 < n) (x y : Circle n) (w : GaussianInt)
    (hw : (denominator (point x) (point y) : GaussianInt) * cross x y = n * w)
    {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ denominator (point x) (point y)) :
    ¬ (p : ℤ) ∣ 2*w.re := by
  let D := denominator (point x) (point y)
  have hD : 0 < D := denominator_pos hn y.property _
  have he : w.re^2 + w.im^2 = (D : ℤ)^2 := by
    have h1 : (emb (point x)).norm = n := by
      apply Int.cast_injective (α := GaussianInt)
      rw [Zsqrtd.norm_eq_mul_conj,emb_norm,Int.cast_natCast]
    have h2 : (emb (point y)).norm = n := by
      apply Int.cast_injective (α := GaussianInt)
      rw [Zsqrtd.norm_eq_mul_conj,emb_norm,Int.cast_natCast]
    have h := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast,cross,Zsqrtd.norm_mul,Zsqrtd.norm_conj,h1,h2,
      Zsqrtd.norm_mul,Zsqrtd.norm_natCast,Zsqrtd.norm_def] at h
    apply mul_left_cancel₀ (show (n:ℤ)*n ≠ 0 by positivity)
    unfold D
    linear_combination -h
  intro hh
  have hd' : (p : ℤ) ∣ (D : ℤ) := Nat.cast_dvd_cast hd
  have ha : (p : ℤ) ∣ w.re := by
    rcases Int.Prime.dvd_mul hp hh with h|h
    · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst p
      have h1 := Int.sq_emod_four w.re
      have h2 := Int.sq_emod_four w.im
      have h3 := Int.sq_emod_four D
      norm_num at hd' ⊢
      omega
    · rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]; exact h
  have hb : (p : ℤ) ∣ w.im := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [show w.im^2 = (D : ℤ)^2 - w.re^2 by linarith]
    exact dvd_sub (pow_dvd_pow_of_dvd hd' _) (pow_dvd_pow_of_dvd ha _)
  obtain ⟨v,hv⟩ := (cast_dvd p w).mpr ⟨ha,hb⟩
  have hc : D ∣ D/p := by
    refine (clear hn x y _).mpr ⟨v,?_⟩
    apply mul_left_cancel₀ (show (p:GaussianInt) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne_zero)
    change (D : GaussianInt) * cross x y = n * w at hw
    rw [← mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' hd,hw,hv]
    ring
  exact (Nat.div_lt_self hD hp.one_lt).not_ge (Nat.le_of_dvd
    (Nat.div_pos (Nat.le_of_dvd hD hd) hp.pos) hc)

theorem clear_star (_hn : 0 < n) (x y : Circle n) (w : GaussianInt)
    (hw : (denominator (point x) (point y) : GaussianInt) * cross x y = n * w) :
    (denominator (point y) (point x) : GaussianInt) * cross y x = n * star w := by
  rw [denominator_symm (show radius (point y) = n from y.property)
    (show radius (point x) = n from x.property)]
  simpa [cross,star_mul,mul_comm] using congrArg star hw

variable (φ : GaussianInt →+* F)
theorem eval_clear (hn : 0 < n) (x y : Circle n) (w : GaussianInt)
    (hw : (denominator (point x) (point y) : GaussianInt) * cross x y = n * w) :
    (denominator (point x) (point y) : F) * ratio φ x y = φ w := by
  have he : (denominator (point x) (point y) : GaussianInt) * emb (point x) = w * emb (point y) := by
    apply mul_right_cancel₀ (star_ne_zero.mpr (nz hn y))
    rw [mul_assoc,mul_assoc,emb_norm,mul_comm w]
    exact hw
  rw [ratio,← mul_div_assoc,div_eq_iff (value_ne φ hn y)]
  simpa only [value,map_mul,map_natCast] using congrArg φ he

omit [NumberField F] in
theorem inf_norm (w : InfinitePlace F) (x : Circle n) :
    w (value φ x) ^ 2 = (n : ℝ) := by
  rw [← w.norm_embedding_eq]
  let g := w.embedding.comp φ
  let j : GaussianInt := Zsqrtd.sqrtd
  have hj : g j = Complex.I ∨ g j = -Complex.I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [sq,← map_mul,show j*j = -1 from by simp [j,Zsqrtd.dmuld],
      map_neg,map_one,Complex.I_sq]
  let a := point x 0
  let b := point x 1
  have he : emb (point x) = a + (b : GaussianInt)*j := by
    ext <;> simp [j,emb,a,b,Zsqrtd.sqrtd] <;> rfl
  change ‖g (emb (point x))‖ ^ 2 = _
  rw [he,map_add,map_mul,map_intCast,map_intCast,← Complex.normSq_eq_norm_sq]
  have hs : (a : ℝ)^2 + (b : ℝ)^2 = n := by exact_mod_cast (show a^2 + b^2 = (n:ℤ) from x.property)
  rcases hj with h|h <;> rw [h] <;> simpa [Complex.normSq_apply,sq] using hs

end Bourgain.Gauss
