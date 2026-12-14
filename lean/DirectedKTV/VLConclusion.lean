import DirectedKTV.VLTV

/-! Theorem 1.1 and Corollary 1.2 as a common contract.
Every accuracy is measured from the least common time over all starts.
For singleton spaces the mixing time is zero at every positive accuracy. -/
noncomputable section
namespace Q8.Rev
open DirectedMix Finset
open scoped Real
variable {S : Type} [Fintype S] [DecidableEq S] {K : Chain S} {n : ℕ}

def goodTimes (K : Chain S) (ε : ℝ) : Set ℕ := {t | ∀ z, tv K z t ≤ ε}

def mixTime (K : Chain S) (ε : ℝ) := sInf (goodTimes K ε)

def deadline (S : Type) [Fintype S] (n : ℕ) (ε : ℝ) :=
  ⌈40000 * (n:ℝ)^9 * (Real.log (Fintype.card S) / 2 + Real.log (1/ε))⌉₊

structure Conclusion (n : ℕ) (K : Chain S) : Prop where
  stationary : ∀ y, ∑ x, 1 / (Fintype.card S:ℝ) * K.P x y = 1 / (Fintype.card S:ℝ)
  detailed : ∀ x y, 1 / (Fintype.card S:ℝ) * K.P x y = 1 / (Fintype.card S:ℝ) * K.P y x
  positive : ∃ t, ∀ x y, 0 < law K x t y
  irreducible : Irreducible K
  rayleigh : PI K (40000 * (n:ℝ)^9)
  spectrum : 1 < Fintype.card S → SecondSpec K (second K)
  gap_lower : 1 < Fintype.card S → 1 / (40000 * (n:ℝ)^9) ≤ gap K
  pointwise : 1 < Fintype.card S → ∀ z t,
    tv K z t ≤ (1/2:ℝ) * √((Fintype.card S:ℝ)-1) * Real.exp (-(t:ℝ)/(40000*(n:ℝ)^9))
  least : ∀ ε : ℝ, 0 < ε → IsLeast (goodTimes K ε) (mixTime K ε)
  bound : ∀ ε : ℝ, 0 < ε → ε < 1 → mixTime K ε ≤ deadline S n ε
  quarter : mixTime K (1/4) ≤ 40000 * n^11
  singleton : Fintype.card S = 1 → ∀ ε : ℝ, 0 < ε → mixTime K ε = 0

omit [DecidableEq S] in
private theorem clock_bound (size : Real.log (Fintype.card S) ≤ (n:ℝ)^2) (hn : 2 ≤ n) :
    deadline S n (1/4) ≤ 40000 * n^11 := by
  apply Nat.ceil_le.mpr
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have t : Real.log (1/(1/4:ℝ)) ≤ 2 := by
    rw [show (1/(1/4:ℝ)) = 2^2 by norm_num,Real.log_pow]
    push_cast
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h : Real.log (Fintype.card S)/2 + Real.log (1/(1/4:ℝ)) ≤ (n:ℝ)^2 :=
    by nlinarith
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 40000*(n:ℝ)^9)).trans
  push_cast
  exact le_of_eq (by ring)

theorem conclusion (hπ : PI K (40000*(n:ℝ)^9))
    (size : Real.log (Fintype.card S) ≤ (n:ℝ)^2) (tiny : n ≤ 1 → Subsingleton S) :
    Conclusion n K := by
  have nt : 1 < Fintype.card S → 2 ≤ n := by
    intro h
    by_contra! hn
    exact (not_le_of_gt h) (Fintype.card_le_one_iff_subsingleton.mpr (tiny (by omega)))
  have cost (h : 1 < Fintype.card S) : 1 < 40000*(n:ℝ)^9 := by
    have u : (1:ℝ) ≤ n := by exact_mod_cast ((by decide : 1 ≤ 2).trans (nt h))
    linarith [one_le_pow₀ (n:=9) u]
  have small (h : Fintype.card S ≤ 1) (ε : ℝ) (he : 0 < ε) (t : ℕ) :
      t ∈ goodTimes K ε := by
    intro x
    have _ : Nonempty S := ⟨x⟩
    have z := Fintype.card_pos (α:=S)
    rw [singleton_tv (by omega)]
    exact he.le
  have pos : ∃ t, ∀ x y, 0 < law K x t y := by
    rcases lt_or_ge 1 (Fintype.card S) with h|h
    · exact positive_power hπ (cost h)
    have _ := Fintype.card_le_one_iff_subsingleton.mp h
    exact ⟨0,fun x y => by simp [law,Subsingleton.elim y x]⟩
  have good (ε : ℝ) (he : 0 < ε) : deadline S n ε ∈ goodTimes K ε := by
    rcases lt_or_ge 1 (Fintype.card S) with h|h
    · exact fun z => mixing K (cost h) hπ he z _ (Nat.le_ceil _)
    exact small h _ he _
  have zero (h : Fintype.card S ≤ 1) (ε : ℝ) (he : 0 < ε) :
      mixTime K ε = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (small h ε he 0))
  refine ⟨uniform_stationary K,uniform_balance K,pos,?_,hπ,second_spec K,
    fun h => gap_bound (zero_lt_one.trans (cost h)) hπ h,
    fun h => tv_exp (cost h) hπ,?_,fun ε he _ => Nat.sInf_le (good ε he),?_,
    fun h => zero h.le⟩
  · obtain ⟨t,h⟩ := pos
    exact fun x y => ⟨t,h x y⟩
  · intro ε he
    exact ⟨Nat.sInf_mem ⟨_,good ε he⟩,fun _ h => Nat.sInf_le h⟩
  · rcases lt_or_ge 1 (Fintype.card S) with h|h
    · exact (Nat.sInf_le (good (1/4) (by norm_num))).trans (clock_bound size (nt h))
    rw [zero h (1/4) (by norm_num)]
    exact Nat.zero_le _
end Q8.Rev
