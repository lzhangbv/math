import DirectedKTV.UPrice

/-! A common final comparison for the two normalizations of the
undirected chain. The supplied trails need not be simple. -/
noncomputable section
namespace Undir.Endgame
open Q8.Repair DirectedMix Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}

def Rates (K : Chain (State d)) :=
  ∀ x y : State d, Switch x y → 1 ≤ (n:ℝ)^4 * K.P x y

theorem pi (tr : ∀ t : Lift.Index d, TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2)
    (K : Chain (State d)) (hc : Rates K) :
    PI K (3*1680*2^25*(n:ℝ)^12) := by
  have hlen : ((3*n^4/16:ℕ):ℝ) ≤ 3/16*(n:ℝ)^4 := by
    have h : 16*((3*n^4/16:ℕ):ℝ) ≤ 3*(n:ℝ)^4 := by
      exact_mod_cast Nat.mul_div_le (3*n^4) 16
    linarith
  rw [show 3*1680*2^25*(n:ℝ)^12 = 3/16*(n:ℝ)^4 * (1680 * 2^29 * (n:ℝ)^8) by ring]
  apply TwoSided.poincare K Lift.wt (fun t => t.fst.1) (fun t => t.fst.2) Price.W
    Lift.wt_nn Lift.demand _ _ _ hlen tr _ (by positivity)
  intro x y h
  obtain ⟨i,hi⟩ := h
  obtain ⟨m,hf,hb⟩ := Price.local_frames x y hi.1
  refine ⟨_,_,_,_,hf,?_⟩
  apply (mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (Fintype.card (State d):ℝ)*2^29 by positivity)).trans
  apply (le_mul_of_one_le_right (by positivity) (hc x y hi.1)).trans
  exact le_of_eq (by ring)

theorem state_card (d : Margin n) : Fintype.card (State d) ≤ 2^(n^2) := by
  refine (Fintype.card_subtype_le (Exact d)).trans ?_
  simp only [Table,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,sq,pow_mul]
  exact le_rfl

theorem log_card (d : Margin n) : Real.log (Fintype.card (State d)) ≤ (n:ℝ)^2 := by
  by_cases h : Fintype.card (State d) = 0
  · rw [h,Nat.cast_zero,Real.log_zero]
    positivity
  have hp : 0 < (Fintype.card (State d):ℝ) := by positivity
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ Real.log ((2:ℝ)^(n^2)) := Real.log_le_log hp (by exact_mod_cast state_card d)
    _ = (n:ℝ)^2 * Real.log 2 := by rw [Real.log_pow,Nat.cast_pow]
    _ ≤ (n:ℝ)^2 := mul_le_of_le_one_right (sq_nonneg _) hl

theorem accuracy (tr : ∀ t : Lift.Index d, TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2)
    (K : Chain (State d)) (hc : Rates K)
    (z : State d) {ε : ℝ} (he : 0 < ε) (t : ℕ)
    (ht : 3*1680*2^25*(n:ℝ)^12 *
      (Real.log (Fintype.card (State d)) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    tv K z t ≤ ε := by
  by_cases hn : 1 ≤ n
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have big : 1 < 3*1680*2^25*(n:ℝ)^12 := by
      linarith only [one_le_pow₀ h1 (n:=12)]
    exact mixing K big (pi tr K hc) he z t ht
  have eq (x : State d) : x = z := by
    apply Subtype.ext
    funext i j
    have hi := i.isLt
    omega
  have card := Fintype.card_eq_one_iff.mpr ⟨z,eq⟩
  have one (x : State d) : law K z t x = 1 := by
    have hs := law_sum K z t
    rw [sum_eq_single x (fun y _ hy => (hy ((eq y).trans (eq x).symm)).elim) (by simp)] at hs
    exact hs
  simpa [tv,center,one,card] using he.le

theorem quarter (tr : ∀ t : Lift.Index d, TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2)
    (K : Chain (State d)) (hc : Rates K) (z : State d) (t : ℕ)
    (ht : 3*1680*2^25*n^12*(n^2+3) ≤ t) : tv K z t ≤ 1/4 := by
  apply accuracy tr K hc z (by norm_num : (0:ℝ)<1/4) t
  rw [show (1:ℝ)/(1/4)=4 by norm_num]
  have hl : Real.log (Fintype.card (State d)) / 2 + Real.log 4 ≤ (n:ℝ)^2 + 3 := by
    linarith [log_card d,sq_nonneg (n:ℝ),Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (by exact_mod_cast ht)

theorem plain_mixing (tr : ∀ t : Lift.Index d, TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2)
    (z : State d) (t : ℕ) (ht : 3*1680*2^25*n^12*(n^2+3) ≤ t) : tv (plain d) z t ≤ 1/4 :=
  quarter tr (plain d) (fun _ _ => BoxTags.plain_budget) z t ht

theorem printed_mixing (tr : ∀ t : Lift.Index d, TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2)
    (z : State d) (t : ℕ) (ht : 3*1680*2^25*n^12*(n^2+3) ≤ t) : tv (printed d) z t ≤ 1/4 :=
  quarter tr (printed d) (fun _ _ => BoxTags.printed_budget) z t ht

end Undir.Endgame
