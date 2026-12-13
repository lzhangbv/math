import Bourgain.Denominator
import Bourgain.Degenerate
import Bourgain.Variation

/-! From geometric reconstruction to a uniform recurrence for the outside mass. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

variable {m n k : ℕ}

def stretch (m : ℕ) : ℝ := 4 + 3*(m : ℝ)
def outside (o : Freq) (R : ℝ) (x : Fin m → Freq) :=
  univ.filter fun i => R < circleDistance (x i) o

theorem two_cover {s : Finset (Fin m)} (hm : 3 ≤ m) (hs : s.card ≤ 2)
    {i : Fin m} (hi : i ∈ s) : ∃ j : Fin m, j ≠ i ∧ ∀ l ∈ s, l = i ∨ l = j := by
  have hsmall : (s.erase i).card ≤ 1 := by rw [card_erase_of_mem hi]; omega
  by_cases h : (s.erase i).Nonempty
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,(mem_erase.mp hj).1,fun l hl => or_iff_not_imp_left.mpr fun hli => ?_⟩
    exact card_le_one.mp hsmall l (mem_erase.mpr ⟨hli,hl⟩) j hj
  · obtain ⟨j,_,hj⟩ := exists_mem_ne (s := (univ : Finset (Fin m))) (by simp; omega) i
    exact ⟨j,hj, fun l hl => Or.inl (by_contra fun hli =>
      h ⟨l,mem_erase.mpr ⟨hli,hl⟩⟩)⟩

theorem outside_three (hm : 3 ≤ m) (hn : 0 < n) {o : Freq} (ho : radius o = n)
    {R : ℝ} (hR : 1 ≤ R) (x : Fin m → Freq) (hx : ∀ i, radius (x i) = n)
    (hd : Nondegenerate x) (hfar : (outside o (stretch m * R) x).Nonempty) :
    3 ≤ (outside o R x).card := by
  obtain ⟨i,hi⟩ := hfar
  have hdist := (mem_filter.mp hi).2
  have hh : R ≤ stretch m * R := le_mul_of_one_le_left (by linarith)
    (by unfold stretch; linarith [(Nat.cast_nonneg (α := ℝ) m)])
  have hi' : i ∈ outside o R x := mem_filter.mpr ⟨mem_univ _,hh.trans_lt hdist⟩
  by_contra! hsmall
  obtain ⟨j,hj,hij⟩ := two_cover hm (by omega) hi'
  have hp : x i + x j ≠ 0 := by
    have hs : ({i,j} : Finset (Fin m)) ≠ univ := by
      intro he
      have hc := congrArg Finset.card he
      rw [card_pair hj.symm, card_univ, Fintype.card_fin] at hc
      omega
    simpa only [sum_pair hj.symm] using hd.2 {i,j} (by simp) hs
  let S := (univ.erase i).erase j
  let z (l : ↥S) := x l.val
  have hz : x i + x j + ∑ l, z l = 0 := by
    have he : ∑ l ∈ S, x l = ∑ l, z l := sum_subtype S (fun l => Iff.rfl) x
    rw [← he, add_assoc, add_sum_erase _ _ (mem_erase.mpr ⟨hj,mem_univ _⟩),
      add_sum_erase _ _ (mem_univ _)]
    exact hd.1
  have ht (l : ↥S) : circleDistance (z l) o ≤ R := by
    by_contra! h
    have hu := hij l.val (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨h1,h2⟩ := mem_erase.mp l.property
    exact hu.elim (mem_erase.mp h2).1 h1
  have hrec := reconstruct_height z hn ho (hx i) (hx j) hp hz hR ht
  have hcard : Fintype.card ↥S ≤ m := by
    rw [Fintype.card_coe]
    exact (card_le_univ S).trans_eq (Fintype.card_fin _)
  have hle : (4 + 3 * (Fintype.card ↥S : ℝ)) ≤ stretch m := by
    unfold stretch
    gcongr
  exact (not_lt.mpr (hrec.trans (mul_le_mul_of_nonneg_right hle (by linarith)))) hdist

def outsideBit (o : Freq) (R : ℝ) (x : Circle n) : ℝ :=
  if R < circleDistance (point x) o then 1 else 0

theorem outsideBit_sq (o : Freq) (R : ℝ) (x : Circle n) :
    outsideBit o R x ^ 2 = outsideBit o R x := by unfold outsideBit; split <;> simp

theorem outsideBit_even (o : Freq) (R : ℝ) (x : Circle n) :
    outsideBit o R (flip n x) = outsideBit o R x := by
  have he : denominator (-point x) o = denominator (point x) o := by
    simp only [denominator, Pi.neg_apply, neg_mul, ← neg_add, ← neg_sub', Int.natAbs_neg]
  have hd : circleDistance (point (flip n x)) o = circleDistance (point x) o := by
    change circleDistance (-point x) o = _
    unfold circleDistance
    rw [he]
  unfold outsideBit
  rw [hd]

variable {a : Circle n → ℝ}

theorem outside_count (o : Freq) (R : ℝ) (x : ↥(support (k+k) a)) :
    count (outsideBit o R) x = ((outside o R (fun i => point (x.val i))).card : ℝ) :=
  sum_boole _ _

theorem outside_count_le (hk : 3 ≤ k) (hn : 0 < n) {o : Freq} (ho : radius o = n)
    {R : ℝ} (hR : 1 ≤ R) (x : ↥(support (k+k) a)) :
    count (outsideBit o (stretch (k+k) * R)) x ≤
      count (outsideBit o R) x * (count (outsideBit o R) x - 1) / 2 +
        ((k+k : ℕ) : ℝ) * bad x.val := by
  rw [outside_count, outside_count]
  let u (i : Fin (k+k)) := point (x.val i)
  let s := outside o R u
  let t := outside o (stretch (k+k)*R) u
  have hcard : t.card ≤ k+k := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hpos : 0 ≤ (s.card : ℝ) * (s.card-1 : ℝ) := by
    rcases Nat.eq_zero_or_pos s.card with h|h
    · simp [h]
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  change (t.card : ℝ) ≤ (s.card : ℝ) * (s.card-1 : ℝ)/2 + _ * bad x.val
  unfold bad
  split
  next hd =>
    by_cases ht : t.Nonempty
    · have hh : (3 : ℝ) ≤ s.card := by
        exact_mod_cast outside_three (by omega : 3 ≤ k+k) hn ho hR u
          (fun i => (x.val i).property) hd ht
      have hs : t ⊆ s := by
        intro i hi
        have hle : R ≤ stretch (k+k) * R := le_mul_of_one_le_left (by linarith)
          (by unfold stretch; linarith [(Nat.cast_nonneg (α := ℝ) (k+k))])
        exact mem_filter.mpr ⟨mem_univ _, hle.trans_lt (mem_filter.mp hi).2⟩
      have hh' : (t.card : ℝ) ≤ s.card := by exact_mod_cast card_le_card hs
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp ht, card_empty, Nat.cast_zero]
      linarith
  next =>
    have hh : (t.card : ℝ) ≤ ((k+k : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith

def outsideMass (a : Circle n → ℝ) (o : Freq) (R : ℝ) := rowMass a (outsideBit o R)

/-- The outside recurrence of §3 with an explicit error term. -/
theorem Extremal.outside_recurrence (hk : 3 ≤ k) (hn : 0 < n) (h : Extremal k a)
    (hpos : 0 < energy k point a) {o : Freq} (ho : radius o = n) {R : ℝ} (hR : 1 ≤ R) :
    outsideMass a o (stretch (k+k) * R) ≤
      outsideMass a o R / 2 + (((k+k : ℕ) : ℝ)-2)/2 * outsideMass a o R ^ 2 +
      2^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a := by
  have ht := h.tail_step (by omega) hpos (outsideBit o R)
    (outsideBit o (stretch (k+k) * R)) (outsideBit_even _ _) (outsideBit_sq _ _)
    (outsideBit_even _ _) (outsideBit_sq _ _) (fun x => bad x.val)
    (outside_count_le hk hn ho hR)
  exact ht.trans (add_le_add le_rfl (degenerate_probability_le hn h.1 hpos))

theorem Extremal.outside_contraction (hk : 3 ≤ k) (hn : 0 < n) (h : Extremal k a)
    (hpos : 0 < energy k point a) {o : Freq} (ho : radius o = n) {R : ℝ} (hR : 1 ≤ R)
    (hsmall : 4 * (((k+k : ℕ) : ℝ)-2) * outsideMass a o R ≤ 1) :
    outsideMass a o (stretch (k+k) * R) ≤ (5/8) * outsideMass a o R +
      2^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a := by
  have hn' : 0 ≤ outsideMass a o R := by
    apply sum_nonneg
    intro i _
    unfold outsideBit
    split <;> positivity
  refine (h.outside_recurrence hk hn hpos ho hR).trans (add_le_add ?_ le_rfl)
  linarith [mul_le_mul_of_nonneg_right hsmall hn']

/-- The iterate is controlled by the initial mass and a single error term,
independently of the number of steps. -/
theorem Extremal.outside_iterate (hk : 3 ≤ k) (hn : 0 < n) (h : Extremal k a)
    (hpos : 0 < energy k point a) {o : Freq} (ho : radius o = n) {R : ℝ} (hR : 1 ≤ R)
    {α ε : ℝ} (hsmall : 4 * (((k+k : ℕ) : ℝ)-2) * α ≤ 1)
    (hinit : outsideMass a o R ≤ α)
    (herr : 2^(k+k) * (1 + energy (k-1) point a)^2 / energy k point a ≤ ε)
    (hε : ε ≤ 3/8 * α) (j : ℕ) :
    outsideMass a o (stretch (k+k)^j * R) ≤ α ∧
    outsideMass a o (stretch (k+k)^j * R) ≤ (5/8)^j * α + 8/3 * ε := by
  have hε' : 0 ≤ ε := le_trans (by positivity) herr
  induction j with
  | zero => simp only [pow_zero,one_mul]; exact ⟨hinit,by linarith⟩
  | succ j ih =>
    have hm : 2 ≤ ((k+k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k+k by omega)
    have hs : 1 ≤ stretch (k+k) := by unfold stretch; linarith
    have hR' : 1 ≤ stretch (k+k)^j * R := hR.trans
      (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hs))
    have hβ := (mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 4 * (((k+k : ℕ) : ℝ)-2)
      from mul_nonneg (by norm_num) (sub_nonneg.mpr hm))).trans hsmall
    have ht := h.outside_contraction hk hn hpos ho hR' hβ
    rw [pow_succ',mul_assoc,pow_succ' (5/8 : ℝ)]
    constructor <;> linarith [ih.1,ih.2]

end Bourgain
