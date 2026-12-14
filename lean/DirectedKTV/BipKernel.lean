import DirectedKTV.BipBase

/-!
# The original bipartite kernel, equation (3.2)

Choose two labels uniformly on each shore, including zero-degree labels,
then choose uniformly which matching to delete. If the matching is not
present or the other is not vacant, hold. An empty proposal space holds.
-/
noncomputable section
namespace Q8.Bip
open Q8.Repair Q8.Kernel Q8.Moves Q8.Unified Finset DirectedMix
open scoped Classical
variable {n : ℕ} {r c : Margin n} (s : Shores r c) {A B : State r c}

def hits (A B : State r c) := (tickets s).filter fun p => run p A = B

def P (A B : State r c) : ℝ :=
  if (tickets s).card = 0 then (if A = B then 1 else 0)
  else ((hits s A B).card : ℝ) / ((tickets s).card : ℝ)

theorem hits_eq (hne : A ≠ B) : hits s A B = Unified.hits 2 A B := by
  ext p
  simp only [hits,Unified.hits,mem_filter,mem_univ,true_and]
  exact ⟨fun x => x.2,fun h => ⟨eligible s ((run_spec hne).mp h),h⟩⟩

theorem hits_hold (A : State r c) : (tickets s).card ≤ 2 * (hits s A A).card := by
  have h : ((tickets s).filter (fun p => ¬run p A = A)).card ≤ (hits s A A).card := by
    refine card_le_card_of_injOn rev ?_ rev_inv.injective.injOn
    intro p hp
    exact mem_filter.mpr ⟨Reduced.reverse_eligible (mem_filter.mp hp).1,reverse_run (mem_filter.mp hp).2⟩
  have hs := card_filter_add_card_filter_not (s := tickets s) (fun p => run p A = A)
  unfold hits at *
  omega

theorem stochastic (A : State r c) : (∑ B, P s A B) = 1 := by
  by_cases hz : (tickets s).card = 0
  · simp [P,hz]
  have ht : (∑ B, ((hits s A B).card : ℝ)) = (tickets s).card := by
    unfold hits
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp
  have hp : ((tickets s).card : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [P,ite_eq_right hz,div_eq_mul_inv,← sum_mul,ht,mul_inv_cancel₀ hp]

theorem nn (A B : State r c) : 0 ≤ P s A B := by
  unfold P
  split
  · split <;> norm_num
  · positivity

theorem hold (A : State r c) : 1 ≤ 2 * P s A A := by
  unfold P
  split
  · norm_num
  next h =>
    have hp : 0 < ((tickets s).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc,le_div_iff₀ hp,one_mul]
    exact_mod_cast hits_hold s A

theorem off_diagonal (hne : A ≠ B) :
    P s A B = if possible 2 A B then 1 / ((tickets s).card : ℝ) else 0 := by
  by_cases h : possible 2 A B
  · have hz : (tickets s).card ≠ 0 := by
      obtain ⟨p,hp⟩ := h
      exact (card_pos.mpr ⟨p,eligible s hp⟩).ne'
    rw [P,ite_eq_right hz,hits_eq s hne,hits_one hne h,Nat.cast_one,ite_eq_left h]
  · rw [P,ite_eq_right h,ite_eq_right hne,hits_eq s hne,hits_zero hne h,Nat.cast_zero,zero_div]
    split <;> rfl

theorem symm (A B : State r c) : P s A B = P s B A := by
  by_cases h : A = B
  · rw [h]
  · rw [off_diagonal s h, off_diagonal s (Ne.symm h), possible_symm]

def chain : Chain (State r c) := ⟨P s,symm s,stochastic s,nn s,hold s⟩

theorem switch_rate (h : Switch A.val B.val) :
    (chain s).P A B = 1 / (2 * (s.U.card.choose 2 : ℝ) * (s.V.card.choose 2 : ℝ)) := by
  change P s A B = _
  rw [off_diagonal s (fun e => h.ne (congrArg Subtype.val e)),
    ite_eq_left (show possible 2 A B from switch_ticket h),ticket_count]
  push_cast
  rfl

private theorem pairs_bound (u : Finset (Fin n)) : 2 * u.card.choose 2 ≤ n^2 := by
  have h := Nat.choose_succ_right_eq u.card 1
  rw [Nat.choose_one_right] at h
  have hu : u.card ≤ n := by simpa using card_le_univ u
  calc
    _ = u.card * (u.card-1) := by rw [Nat.mul_comm 2]; exact h
    _ ≤ n*n := Nat.mul_le_mul hu (by omega)
    _ = n^2 := (pow_two _).symm

theorem lower (h : Switch A.val B.val) : 1 ≤ (n:ℝ)^4 * (chain s).P A B := by
  have hp : 0 < ((tickets s).card : ℝ) := by
    obtain ⟨p,hp⟩ := switch_ticket (A:=A) (B:=B) h
    exact_mod_cast (card_pos.mpr ⟨p,eligible s hp⟩)
  change 1 ≤ _ * P s A B
  rw [off_diagonal s (fun e => h.ne (congrArg Subtype.val e)),
    ite_eq_left (show possible 2 A B from switch_ticket h),← mul_div_assoc,
    le_div_iff₀ hp,one_mul,mul_one]
  have hb : (tickets s).card ≤ n^4 := by
    rw [ticket_count,show n^4 = n^2 * n^2 by ring]
    exact Nat.mul_le_mul (pairs_bound s.U) (by have := pairs_bound s.V; omega)
  exact_mod_cast hb

def process (z : State r c) : ℕ → State r c → ℝ
  | 0 => fun x => if x = z then 1 else 0
  | t+1 => fun y => ∑ x, process z t x * P s x y

theorem process_eq (z : State r c) (t : ℕ) : process s z t = law (chain s) z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [process,ih,law_forward]
    rfl

end Q8.Bip
