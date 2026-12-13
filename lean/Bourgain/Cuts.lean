import Bourgain.Valuation
import Bourgain.PoolTransfer

noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Gauss
variable {n p : ℕ}

theorem level_le (hn : 0 < n) (hp : Nat.Prime p) (x : Circle n) :
    level p x ≤ n.factorization p := by
  unfold level
  split
  · rename_i hs
    have h := norm_val hn (Classical.choice hs).prime x
    rw [(Classical.choice hs).natval hp hn] at h
    exact (Nat.le_add_right _ _).trans_eq h
  · exact Nat.zero_le _

theorem denom_prod (hn : 0 < n) (x y : Circle n) :
    denominator (point x) (point y) = ∏ p ∈ n.primeFactors, p ^ gap x y p := by
  let D := denominator (point x) (point y)
  have hD : 0 < D := denominator_pos hn y.property (point x)
  have h := (clear_iff hn hD x y).mp (dvd_refl _)
  apply Nat.dvd_antisymm
  · have hp : 0 < ∏ p ∈ n.primeFactors, p ^ gap x y p :=
      prod_pos fun i hi => pow_pos (Nat.mem_primeFactors.mp hi).1.pos _
    refine (clear_iff hn hp x y).mpr fun p hq => ?_
    rw [← (Nat.mem_primeFactors.mp hq).1.pow_dvd_iff_le_factorization hp.ne']
    exact dvd_prod_of_mem _ hq
  · apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr fun i hi =>
      pow_ne_zero _ (Nat.mem_primeFactors.mp hi).1.ne_zero) hD.ne').mp
    intro p
    rw [Nat.factorization_prod_apply (fun i hi => pow_ne_zero _ (Nat.mem_primeFactors.mp hi).1.ne_zero)]
    by_cases hp : p ∈ n.primeFactors
    · rw [sum_eq_single_of_mem p hp]
      · rw [(Nat.mem_primeFactors.mp hp).1.factorization_pow, Finsupp.single_eq_same]
        exact h p hp
      · intro q hq hnq
        rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow, Finsupp.single_eq_of_ne hnq.symm]
    · rw [sum_eq_zero (fun q hq => by
        rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow,
          Finsupp.single_eq_of_ne (show p ≠ q from fun h => hp (h.symm ▸ hq))])]
      exact Nat.zero_le _

abbrev Cut (n : ℕ) := Σ p : ↥n.primeFactors, Fin (n.factorization p.val)
def pr (b : Cut n) := b.1.val
theorem prime_pr (b : Cut n) : Nat.Prime (pr b) := (Nat.mem_primeFactors.mp b.1.property).1

def bit (b : Cut n) (x : Circle n) : Prop := b.2.val < level (pr b) x
def tests (o x : Circle n) := univ.filter (fun b : Cut n => bit b x ≠ bit b o)

theorem flip_bit (b : Cut n) (x : Circle n) : bit b (flip n x) = bit b x := by
  unfold bit level
  split
  · rw [show point (flip n x) = - point x from rfl,map_neg,multiplicity_neg]
  · rfl

theorem count_cut {a b e : ℕ} (ha : a ≤ e) (hb : b ≤ e) (w : ℝ) :
    (∑ i : Fin e, if ((i.val < a) ≠ (i.val < b)) then w else 0) =
      ((a-b+(b-a) : ℕ) : ℝ) * w := by
  let P (i : ℕ) := ((i < a) ≠ (i < b))
  have hf : (range e).filter P = Ico (min a b) (max a b) := by
    ext i
    simp only [mem_filter,mem_range,P,mem_Ico,ne_eq,eq_iff_iff]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if P i then w else 0),← sum_filter,hf,
    sum_const,Nat.card_Ico, nsmul_eq_mul,show max a b - min a b = a-b+(b-a) by omega]

theorem distance_sum (hn : 0 < n) (o x : Circle n) :
    (∑ b ∈ tests o x, Real.log (pr b)) = 2 * circleDistance (point x) (point o) := by
  rw [tests,sum_filter,Fintype.sum_sigma,circleDistance,denom_prod hn,
    Nat.cast_prod,Real.log_prod (by
      intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero)),
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sum_subtype n.primeFactors (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro p _
  rw [Nat.cast_pow,Real.log_pow]
  have h := (Nat.mem_primeFactors.mp p.property).1
  unfold gap
  rw [← count_cut (level_le hn h x) (level_le hn h o)]
  apply sum_congr rfl
  intro i _
  simp only [bit,pr]
  congr 1

theorem primes_tests (hn : 0 < n) (o x : Circle n) :
    primeSupport (point x) (point o) ⊆ (tests o x).image pr := by
  intro p hp
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [denom_prod hn] at hd
  obtain ⟨q,hq,h⟩ := hpr.prime.dvd_finsetProd_iff _ |>.mp hd
  have hq' := (Nat.mem_primeFactors.mp hq).1
  have he : q = p := (hq'.dvd_iff_eq hpr.ne_one).mp (hpr.dvd_of_dvd_pow h)
  subst q
  have hg : gap x o p ≠ 0 := fun hz => hpr.not_dvd_one (by simpa [hz] using h)
  unfold gap at hg
  have hl := level_le hn hpr x
  have hr := level_le hn hpr o
  refine mem_image.mpr ⟨⟨⟨p,hq⟩,⟨min (level p x) (level p o),by change _ < n.factorization p; omega⟩⟩,
    mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  simp only [bit,pr,ne_eq,eq_iff_iff]
  omega

end Bourgain.Gauss
