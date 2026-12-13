import Bourgain.Spread
import Bourgain.ChoosePools

/-! Choose an integer radius. At the bottom scale a nondegenerate tuple
cannot lie in a single orbit of the Gaussian units. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {n k m : ℕ} {a : Circle n → ℝ}

theorem choose_scale (ha : a ∈ evenUnit n) {α : ℝ} (hα : 0 < α) :
    ∃ (H : ℝ) (o : Circle n), 1 ≤ H ∧ outsideMass a (point o) H ≤ α ∧
      (H = 1 ∨ ∀ y : Circle n, α ≤ outsideMass a (point y) (H/2)) := by
  have hu : (univ : Finset (Circle n)).Nonempty := by
    by_contra! h
    have he := ha.2.2
    rw [h,sum_empty] at he
    exact zero_ne_one he
  let o := hu.choose
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun x => circleDistance (point x) (point o)) hu
  obtain ⟨l,hl⟩ := exists_nat_gt (circleDistance (point z) (point o))
  let P (j : ℕ) := ∃ y : Circle n, outsideMass a (point y) (j+1) ≤ α
  have hp : ∃ j, P j := by
    refine ⟨l,o,?_⟩
    have h0 (x : Circle n) : outsideBit (point o) (l+1) x = 0 :=
      ite_eq_right (not_lt.mpr ((hz x (mem_univ _)).trans (by linarith)))
    simpa [outsideMass,rowMass,h0] using hα.le
  obtain ⟨y,hy⟩ := Nat.find_spec hp
  refine ⟨(Nat.find hp : ℝ)+1,y,by linarith [Nat.cast_nonneg (α := ℝ) (Nat.find hp)],hy,?_⟩
  cases h : Nat.find hp with
  | zero => left; simp
  | succ j =>
    right
    intro x
    have hb : α < outsideMass a (point x) (j+1) :=
      lt_of_not_ge (fun ht => Nat.find_min hp (show j < Nat.find hp by omega) ⟨x,ht⟩)
    apply hb.le.trans
    apply sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold outsideBit
    rw [Nat.cast_succ]
    split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) j]

def localized (c C H : ℝ) (o : Circle n) (x : Fin m → Circle n) :=
  Nondegenerate (point ∘ x) ∧ Wide c H x ∧ ∀ i, circleDistance (point (x i)) (point o) ≤ C*H

theorem localized_mass (hk : 3 ≤ k) (hn : 0 < n) (ha : Extremal k a)
    (hp : 0 < energy k point a) {H α c C : ℝ} (hh : 1 ≤ H)
    (hα : 0 < α) (h1 : α ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ α/16) (hc' : c ≤ Real.log 2 / 2)
    (ho : H = 1 ∨ ∀ o : Circle n, α ≤ outsideMass a (point o) (H/2))
    (o : Circle n)
    (he : 2^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a ≤ α/32)
    (ht : ((k+k : ℕ) : ℝ) * outsideMass a (point o) (C*H) ≤ α/32) :
    α/16 ≤ (momentLaw k ha.1 hp).prob (univ.filter fun x => localized c C H o x.val) := by
  let P := momentLaw k ha.1 hp
  let W (x : ↥(support (k+k) a)) : ℝ := if H = 1 ∨ Wide c H x.val then 1 else 0
  have hw : α/8 ≤ ∑ x, P.p x * W x := by
    by_cases hu : H = 1
    · simp only [W,hu,true_or,ite_true,mul_one,P.total];linarith
    · simpa [W,hu,P] using spread hk hn ha hp (zero_lt_one.trans_le hh) hα hc0 hc (ho.resolve_left hu)
  let L (x : ↥(support (k+k) a)) := localized c C H o x.val
  let f : Circle n → ℝ := outsideBit (point o) (C*H)
  have hle (x : ↥(support (k+k) a)) :
      W x ≤ (if L x then 1 else 0) + bad x.val + count f x := by
    have hv : 0 ≤ count f x := sum_nonneg (fun i _ => by unfold f outsideBit; split <;> norm_num)
    have hb : 0 ≤ bad x.val := by unfold bad; split <;> norm_num
    unfold W
    split
    · rename_i h
      by_cases hd : Nondegenerate (point ∘ x.val)
      · have hs : Wide c H x.val := h.elim (fun h => h.symm ▸ unit_wide hn (by omega) x.val hd hc') id
        by_cases hl : L x
        · rw [ite_eq_left hl];linarith
        · rw [ite_eq_right hl]
          obtain ⟨i,hi⟩ : ∃ i, C*H < circleDistance (point (x.val i)) (point o) := by
            by_contra! h'
            exact hl ⟨hd,hs,h'⟩
          have ht' : 1 ≤ count f x := by
            unfold f
            rw [outside_count]
            exact_mod_cast card_pos.mpr (show (outside (point o) (C*H) (point ∘ x.val)).Nonempty
              from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩)
          linarith
      · have he' : bad x.val = 1 := ite_eq_right hd
        split <;> linarith
    · split <;> linarith
  have hs := hw.trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hle x) (P.pos x).le))
  have hm := (ha.count_moments (by omega) hp f (outsideBit_even _ _) (outsideBit_sq _ _)).1
  have ht' : ∑ x, P.p x * count f x ≤ α / 32 := hm.le.trans ht
  have he' : ∑ x, P.p x * bad x.val ≤ α / 32 := (degenerate_probability_le hn ha.1 hp).trans he
  simp only [mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero] at hs
  change α / 16 ≤ P.prob (univ.filter L)
  rw [Law.prob,sum_filter]
  linarith

end Bourgain
