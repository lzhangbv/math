import Bourgain.Reduction
import Bourgain.FiniteEntropy

/-! The positive-support probability space of §3, with the exact normalization. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {n : ℕ}

def zeroWeight (m : ℕ) (a : Circle n → ℝ) (x : Fin m → Circle n) : ℝ :=
  if tupleSum m point x = 0 then tupleProd m a x else 0

theorem zeroWeight_nonneg (m : ℕ) {a : Circle n → ℝ} (ha : ∀ x, 0 ≤ a x)
    (x : Fin m → Circle n) : 0 ≤ zeroWeight m a x := by
  unfold zeroWeight
  split
  · exact prod_nonneg fun i _ => ha _
  · exact le_rfl

def signedAppend (k n : ℕ) :
    ((Fin k → Circle n) × (Fin k → Circle n)) ≃ (Fin (k+k) → Circle n) :=
  ((Equiv.refl _).prodCongr ((Equiv.refl (Fin k)).arrowCongr (flip n))).trans
    (Fin.appendEquiv k k)

theorem energy_zero_sum (k : ℕ) (a : Circle n → ℝ) (he : ∀ x, a (flip n x) = a x) :
    energy k point a = ∑ x, zeroWeight (k+k) a x := by
  rw [← Equiv.sum_comp (signedAppend k n) (zeroWeight (k+k) a), Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change _ = zeroWeight (k+k) a (Fin.append x (fun i => flip n (y i)))
  have hv (u : Circle n) : point (flip n u) = -point u := rfl
  simp only [zeroWeight, tupleSum, tupleProd, Fin.sum_univ_add, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, hv, he, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]
  split <;> simp_all

def support (m : ℕ) (a : Circle n → ℝ) :=
  univ.filter (fun x => 0 < zeroWeight m a x)

theorem support_zero_sum (m : ℕ) {a : Circle n → ℝ} (x : ↥(support m a)) :
    tupleSum m point x.val = 0 := by
  have hx : 0 < zeroWeight m a x.val := (mem_filter.mp x.property).2
  unfold zeroWeight at hx
  split at hx
  · assumption
  · exact False.elim (lt_irrefl _ hx)

theorem sum_support (m : ℕ) {a : Circle n → ℝ} (ha : ∀ x, 0 ≤ a x) (f : (Fin m → Circle n) → ℝ) :
    (∑ x : ↥(support m a), zeroWeight m a x.val * f x.val) =
      ∑ x, zeroWeight m a x * f x := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro x hx
  have hn : ¬ 0 < zeroWeight m a x :=
    fun h => hx ⟨⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩
  rw [le_antisymm (not_lt.mp hn) (zeroWeight_nonneg m ha x), zero_mul]

def momentLaw (k : ℕ) {a : Circle n → ℝ} (ha : a ∈ evenUnit n)
    (hpos : 0 < energy k point a) : Law ↥(support (k+k) a) where
  p x := zeroWeight (k+k) a x.val / energy k point a
  pos x := div_pos (mem_filter.mp x.property).2 hpos
  total := by
    have hs := sum_support (k+k) ha.1 (fun _ => 1)
    simp only [mul_one] at hs
    rw [← sum_div, hs, ← energy_zero_sum k a ha.2.1, div_self hpos.ne']

theorem energy_perturb (k : ℕ) (a f : Circle n → ℝ) (he : ∀ x, a (flip n x) = a x)
    (hf : ∀ x, f (flip n x) = f x) :
    energy k point (fun i => a i * f i) =
    ∑ x, zeroWeight (k+k) a x * tupleProd (k+k) f x := by
  rw [energy_zero_sum k _ (fun x => by rw [he, hf])]
  refine sum_congr rfl fun x _ => ?_
  unfold zeroWeight tupleProd
  split
  · rw [prod_mul_distrib]
  · rw [zero_mul]

/-- Product inequality for a perturbation of the symmetric extremizer. -/
theorem Extremal.perturb {k : ℕ} (hk : 0 < k) {a : Circle n → ℝ}
    (h : Extremal k a) (hpos : 0 < energy k point a) (f : Circle n → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hf : ∀ x, f (flip n x) = f x) :
    ∑ x : ↥(support (k+k) a), (momentLaw k h.1 hpos).p x * tupleProd (k+k) f x.val ≤
      (∑ i, (a i * f i) ^ 2) ^ k := by
  let C := energy k point a ^ ((↑(2*k : ℕ) : ℝ)⁻¹)
  have hc : C ^ (2*k) = energy k point a :=
    Real.rpow_inv_natCast_pow hpos.le (by omega)
  have hm (b : Circle n → ℝ) (hb : Extremal k b) : energy k point b ≤ C ^ (2*k) := by
    rw [hc]
    exact h.2 hb.1
  have hv := ExtremalBound.homogeneous hk hm (fun i => a i * f i)
    (fun x => mul_nonneg (h.1.1 x) (hn x)) (fun x => by rw [h.1.2.1, hf])
  rw [hc, energy_perturb k a f h.1.2.1 hf] at hv
  simp only [momentLaw, div_mul_eq_mul_div, ← sum_div]
  rw [sum_support _ h.1.1, div_le_iff₀ hpos, mul_comm]
  exact hv

end Bourgain
