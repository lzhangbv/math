import DirectedKTV.UndirCount

/-! Two normalizations for the unconstrained switch chain. The kernel
'plain' samples one uniform ordered quadruple. The kernel 'printed'
adds an independent half-hold to obtain the rate of (3.1). -/
noncomputable section
namespace Undir
open Q8.Repair Q8.Kernel Finset DirectedMix
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : State d}

theorem hits_hold (A : State d) : (quads n).card ≤ 2 * (hits A A).card := by
  have h : ((quads n).filter (fun p => ¬run A p = A)).card ≤ (hits A A).card := by
    have inv : Function.Involutive (@rev n) := rev_inv
    refine card_le_card_of_injOn rev ?_ inv.injective.injOn
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,rev_hold (mem_filter.mp hp).2⟩
  have hs := card_filter_add_card_filter_not (s := quads n) (fun p => run A p = A)
  unfold hits at *
  omega

def P (A B : State d) : ℝ :=
  if (quads n).card = 0 then (if A = B then 1 else 0)
  else ((hits A B).card : ℝ) / ((quads n).card : ℝ)

theorem row_sum (A : State d) : (∑ B, P A B) = 1 := by
  by_cases hz : (quads n).card = 0
  · simp [P,hz]
  have ht : (∑ B, ((hits A B).card : ℝ)) = (quads n).card := by
    unfold hits
    simp_rw [← sum_boole]
    rw [sum_comm]; simp
  have hp : ((quads n).card : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [P,ite_eq_right hz,div_eq_mul_inv,← sum_mul,ht,mul_inv_cancel₀ hp]

theorem holding (A : State d) : 1 ≤ 2 * P A A := by
  unfold P
  split
  · norm_num
  next h =>
    have hp : 0 < ((quads n).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact_mod_cast hits_hold A

theorem plain_rate (hs : Switch A B) : P A B = 1 / (6 * (n.choose 4 : ℝ)) := by
  have hp : 0 < (quads n).card := by
    have h : (hits A B).card ≤ (quads n).card := card_filter_le _ _
    rw [multiplicity hs] at h; omega
  rw [P,ite_eq_right hp.ne',multiplicity hs,nquads,
    Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 4 = 24 by decide]
  push_cast
  rw [show 24 * (n.choose 4 : ℝ) = 4 * (6 * (n.choose 4 : ℝ)) by ring]
  simpa only [mul_one] using (mul_div_mul_left (1:ℝ) (6 * (n.choose 4 : ℝ)) (show (4:ℝ) ≠ 0 by norm_num))

theorem other_rate (hne : A ≠ B) (hs : ¬Switch A B) : P A B = 0 := by
  simp [P,hne,no_hit hne hs]

theorem symmetric (A B : State d) : P A B = P B A := by
  by_cases he : A = B
  · subst B; rfl
  by_cases hs : Switch A B
  · rw [plain_rate hs,plain_rate hs.symm]
  rw [other_rate he hs,other_rate (Ne.symm he) (fun h => hs h.symm)]

def plain (d : Margin n) : Chain (State d) where
  P := P
  symm := symmetric
  row := row_sum
  nn A B := by unfold P; split
               · split <;> norm_num
               · positivity
  hold := holding

def printed (d : Margin n) : Chain (State d) where
  P A B := ((if A = B then 1 else 0) + P A B) / 2
  symm A B := by simp only [symmetric A B,eq_comm (a:=A)]
  row A := by simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,row_sum]; norm_num
  nn A B := by
    have hn : 0 ≤ P A B := (plain d).nn A B
    split <;> positivity
  hold A := by
    have hn : 0 ≤ P A A := (plain d).nn A A
    simp only [ite_true]
    linarith

theorem printed_rate (hs : Switch A B) :
    (printed d).P A B = 1 / (12 * (n.choose 4 : ℝ)) := by
  change ((if A = B then 1 else 0) + P A B) / 2 = _
  rw [ite_eq_right hs.ne,zero_add,plain_rate hs,div_div]
  congr 1
  ring

theorem printed_equation (hs : Switch A B) :
    (printed d).P A B = 1 / (2 * (n.choose 2 : ℝ) * ((n-2).choose 2 : ℝ)) := by
  rw [printed_rate hs]
  have he : n.descFactorial 4 = n.descFactorial 2 * (n-2).descFactorial 2 := by
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,Nat.sub_sub]
    ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 4 = 24 by decide,
    show Nat.factorial 2 = 2 by decide] at he
  have hreal : (24:ℝ) * (n.choose 4 : ℝ) =
      (2 * (n.choose 2 : ℝ)) * (2 * ((n-2).choose 2 : ℝ)) := by exact_mod_cast he
  congr 1
  linarith

end Undir
