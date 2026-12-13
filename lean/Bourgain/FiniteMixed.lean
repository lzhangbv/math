import Bourgain.Matching
import Bourgain.Interpolation

noncomputable section
open Finset
open scoped BigOperators Classical
namespace Bourgain
variable {I Z : Type} [Fintype I] [Fintype Z] {m q : ℕ} {θ τ : ℝ}

theorem mixed_expect (hm : 0 < m) (ht : 0 ≤ θ) (hu : 0 ≤ τ)
    (hpow : 2*θ + q*τ = 1) (hsum : θ + τ + Fintype.card I * (m : ℝ)⁻¹ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Z → ℝ) (f : I → Z → ℝ) (hg : ∀ x, 0 ≤ g x) (hf : ∀ i x, 0 ≤ f i x)
    (hg2 : (𝔼 x, g x ^ 2) ≤ a ^ 2) (hgq : (𝔼 x, g x ^ q) ≤ b ^ q)
    (hfm : ∀ i, (𝔼 x, f i x ^ m) ≤ 1) :
    (𝔼 x, g x * ∏ i, f i x) ≤ a ^ (2*θ) * b ^ (q*τ : ℝ) := by
  have h := expect_le_expect (s := univ) fun x _ =>
    mixed_pointwise hm ht hu hpow hsum (hg x) ha hb (fun i => f i x) (fun i => hf i x)
  simp only [div_mul_eq_mul_div, ← expect_div,expect_add_distrib,expect_sum_comm,
    ← Finset.mul_expect,div_pow] at h
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_of_le_one_right (by positivity : 0 ≤ (m : ℝ)⁻¹) (hfm i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  have h1 := mul_le_of_le_one_right ht ((div_le_one (by positivity)).mpr hg2)
  have h2 := mul_le_of_le_one_right hu ((div_le_one (by positivity)).mpr hgq)
  exact (div_le_one (by positivity)).mp (h.trans ((add_le_add (add_le_add h1 h2) hs).trans_eq hsum))

def other {r : ℕ} (i j : Fin r) := (univ.erase i).erase j

def compressed {r : ℕ} (i j : Fin r) (F : Fin r → Z → ℂ) (C : ℝ) :
    Option ↥(other i j) → Z → ℝ
  | none, x => ‖F i x * F j x‖ / C^2
  | some l, x => ‖F l x‖ / C

omit [Fintype Z] in
theorem compressed_prod {r : ℕ} {i j : Fin r} (hij : i ≠ j) (F : Fin r → Z → ℂ)
    {C : ℝ} (hc : 0 < C) (x : Z) :
    C ^ r * (∏ l, compressed i j F C l x) = ‖∏ i, F i x‖ := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hcard : (other i j).card+2 = r := by
    have hh := card_erase_add_one hj
    have hi := card_erase_add_one (mem_univ i)
    rw [card_univ,Fintype.card_fin] at hi
    unfold other; omega
  have he : C^r = C^(other i j).card * C^2 := by rw [← pow_add,hcard]
  rw [Fintype.prod_option, norm_prod]
  simp only [compressed,norm_mul,prod_div_distrib,prod_const,card_univ,Fintype.card_coe]
  rw [prod_coe_sort (other i j) (fun t => ‖F t x‖),he,
    ← mul_prod_erase univ (fun i => ‖F i x‖) (mem_univ i),
    ← mul_prod_erase (univ.erase i) (fun i => ‖F i x‖) hj]
  unfold other
  field_simp

theorem compress_bound {r : ℕ} {i j : Fin r} (hij : i ≠ j) (F : Fin r → Z → ℂ)
    {C : ℝ} (hc : 0 < C)
    (hf : ∀ l, (𝔼 x, ‖F l x‖ ^ m) ≤ C^m)
    (hp : (𝔼 x, ‖F i x * F j x‖ ^ m) ≤ C^m * C^m)
    (hm : 0 < m) (ht : 0 ≤ θ) (hu : 0 ≤ τ)
    (hpow : 2*θ + q*τ = 1) (hsum : θ + τ + ((r-1 : ℕ) : ℝ) * (m : ℝ)⁻¹ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : Z → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hg2 : (𝔼 x, g x ^ 2) ≤ a ^ 2) (hgq : (𝔼 x, g x ^ q) ≤ b ^ q) :
    (𝔼 x, g x * ‖∏ i, F i x‖) ≤ C^r * (a ^ (2*θ) * b ^ (q*τ : ℝ)) := by
  have hcard : Fintype.card (Option ↥(other i j)) = r-1 := by
    rw [Fintype.card_option,Fintype.card_coe]
    have hh := card_erase_add_one (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
    have hi := card_erase_add_one (mem_univ i)
    rw [card_univ,Fintype.card_fin] at hi
    unfold other; omega
  have hfm (l : Option ↥(other i j)) : (𝔼 x, compressed i j F C l x ^ m) ≤ 1 := by
    cases l with
    | none =>
      simp only [compressed,div_pow,← expect_div]
      rw [div_le_one (by positivity),← pow_mul,two_mul,pow_add]
      exact hp
    | some l =>
      simp only [compressed,div_pow,← expect_div]
      exact (div_le_one (by positivity)).mpr (hf l.val)
  have hn (l : Option ↥(other i j)) (x : Z) : 0 ≤ compressed i j F C l x := by
    cases l <;> simp only [compressed] <;> positivity
  have hh := mixed_expect hm ht hu hpow (I := Option ↥(other i j))
    (by rw [hcard]; exact hsum) ha hb g (compressed i j F C) hg hn hg2 hgq hfm
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (pow_nonneg hc.le r))
  rw [Finset.mul_expect]
  exact expect_congr rfl fun x _ => by rw [← compressed_prod hij F hc x]; ring

end Bourgain
