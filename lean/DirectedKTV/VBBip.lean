import DirectedKTV.BipSupport

/-! Section 6.2. The size parameter counts the larger shore, even when the
matrix is embedded into a larger ambient label set with unused labels. -/
noncomputable section
namespace Q8.Bip
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset
open scoped Classical
variable {m : ℕ} {r c : Margin m} (s : Shores r c)

def size := max s.U.card s.V.card

theorem row_le : (Reduced.active r).card ≤ size s :=
  (card_le_card s.out).trans (le_max_left _ _)
theorem col_le : (Reduced.active c).card ≤ size s :=
  (card_le_card s.inn).trans (le_max_right _ _)

theorem count : Fintype.card (State r c) ≤ 2^(s.U.card * s.V.card) := by
  rw [Fintype.card_congr (shoresEquiv s)]
  apply (Fintype.card_subtype_le (Margins s)).trans
  simp only [RectTable,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    ←pow_mul,Nat.mul_comm]
  exact le_rfl

theorem size_count : Fintype.card (State r c) ≤ 2^(size s ^ 2) :=
  (count s).trans (Nat.pow_le_pow_right (by decide) (by
    rw [sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))

theorem log_count : Real.log (Fintype.card (State r c)) ≤ (size s : ℝ)^2 := by
  by_cases h : Fintype.card (State r c) = 0
  · rw [h,Nat.cast_zero,Real.log_zero]; positivity
  have hp : 0 < (Fintype.card (State r c) : ℝ) := by positivity
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (Real.log_le_log hp (show (Fintype.card (State r c):ℝ) ≤ (2:ℝ)^(size s ^ 2)
    by exact_mod_cast size_count s)).trans
  rw [Real.log_pow,Nat.cast_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) h2

private theorem pairs {a b : ℕ} (le : a ≤ b) : 2 * a.choose 2 ≤ b^2 := by
  have h := Nat.choose_succ_right_eq a 1
  rw [Nat.choose_one_right] at h
  rw [Nat.mul_comm 2,h,pow_two]
  exact Nat.mul_le_mul le ((Nat.sub_le _ _).trans le)

theorem rate {A B : State r c} (h : Switch A.val B.val) :
    1 ≤ (size s:ℝ)^4 * (chain s).P A B := by
  have hp : 0 < ((tickets s).card : ℝ) := by
    obtain ⟨p,hp⟩ := switch_ticket (A:=A) (B:=B) h
    exact_mod_cast (card_pos.mpr ⟨p,eligible s hp⟩)
  change 1 ≤ _ * P s A B
  rw [off_diagonal s (fun e => h.ne (congrArg Subtype.val e)),
    ite_eq_left (show possible 2 A B from switch_ticket h),←mul_div_assoc,
    le_div_iff₀ hp,one_mul,mul_one]
  have hb : (tickets s).card ≤ size s ^ 4 := by
    rw [ticket_count,show size s ^ 4 = size s ^ 2 * size s ^ 2 by ring]
    refine Nat.mul_le_mul (pairs (le_max_left _ _)) ?_
    have := pairs (show s.V.card ≤ size s from le_max_right _ _)
    omega
  exact_mod_cast hb

theorem small_shore (h : s.U.card ≤ 1 ∨ s.V.card ≤ 1) : Subsingleton (State r c) := by
  constructor
  intro A B
  apply (shoresEquiv s).injective
  apply Subtype.ext
  let X := shoresEquiv s A
  let Y := shoresEquiv s B
  change X.val = Y.val
  funext i j
  have key : (X.val i j).toNat = (Y.val i j).toNat := by
    rcases h with h|h
    · have _ : Subsingleton (↥s.U) := Fintype.card_le_one_iff_subsingleton.mp
        (by simpa using h)
      have h' := (X.property.cols j).trans (Y.property.cols j).symm
      simpa only [sum_eq_single i (fun k _ hk => (hk (Subsingleton.elim _ _)).elim)
        (fun hi => (hi (mem_univ _)).elim)] using h'
    have _ : Subsingleton (↥s.V) := Fintype.card_le_one_iff_subsingleton.mp
      (by simpa using h)
    have h' := (X.property.rows i).trans (Y.property.rows i).symm
    simpa only [sum_eq_single j (fun k _ hk => (hk (Subsingleton.elim _ _)).elim)
      (fun hj => (hj (mem_univ _)).elim)] using h'
  revert key;cases X.val i j <;> cases Y.val i j <;> decide

theorem tiny (h : size s ≤ 1) : Subsingleton (State r c) :=
  small_shore s (.inl ((le_max_left _ _).trans h))

end Q8.Bip
