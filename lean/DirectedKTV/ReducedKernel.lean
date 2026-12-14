import DirectedKTV.ReducedBase

/-!
# Active-shore transition probabilities

Each of the two uniform branches has probability one half. No extra
laziness is inserted. Swapping the two matchings injects each successful
ticket into the failures, including for non-induced six-cycles.
-/
noncomputable section
namespace Q8.Reduced
open Q8.Unified Q8.Repair Q8.Kernel Q8.Moves Finset DirectedMix
open scoped Classical
variable {n k : ℕ} {r c : Margin n} {A B : State r c}

theorem occupied_active {i j : Fin n} (e : A.val i j = true) :
    i ∈ active r ∧ j ∈ active c := by
  have hi := single_le_sum (s:=univ) (f:=fun y => (A.val i y).toNat)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hj := single_le_sum (s:=univ) (f:=fun x => (A.val x j).toNat)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change (A.val i j).toNat ≤ row A.val i at hi
  change (A.val i j).toNat ≤ col A.val j at hj
  rw [A.property.rows i,e,Bool.toNat_true] at hi
  rw [A.property.cols j,e,Bool.toNat_true] at hj
  exact ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩

theorem inactive_rows (A : State r c) (i : Fin n) (hi : i ∉ active r) (j : Fin n) :
    A.val i j = false := by
  cases e : A.val i j
  · rfl
  · exact (hi (occupied_active (A:=A) e).1).elim

theorem inactive_cols (A : State r c) (j : Fin n) (hj : j ∉ active c) (i : Fin n) :
    A.val i j = false := by
  cases e : A.val i j
  · rfl
  · exact (hj (occupied_active (A:=A) e).2).elim

/-- Every row and column of an accepted ticket contains a removed arc. -/
theorem eligible_of_goes {p : Ticket n k} (h : Goes p A B) :
    p ∈ activeTickets k r c := by
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro i hi
    obtain ⟨j,hij⟩ := (row_set p i).mp hi
    exact (occupied_active (A:=A) ((h.del i j).mp hij).1).1
  · intro j hj
    obtain ⟨i,hij⟩ := (col_set p j).mp hj
    exact (occupied_active (A:=A) ((h.del i j).mp hij).1).2

theorem hits_eq (hne : A ≠ B) (k : ℕ) : hits k A B = Unified.hits k A B := by
  ext p
  simp only [hits,Unified.hits,mem_filter,mem_univ,true_and]
  exact ⟨fun x => x.2,fun h => ⟨eligible_of_goes ((run_spec hne).mp h),h⟩⟩

theorem possible_nonempty (h : possible k A B) : 0 < (activeTickets k r c).card := by
  obtain ⟨p,hp⟩ := h
  exact card_pos.mpr ⟨p,eligible_of_goes hp⟩

theorem reverse_eligible {p : Ticket n k} (hp : p ∈ activeTickets k r c) :
    rev p ∈ activeTickets k r c := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2⟩

theorem hits_hold (k : ℕ) (A : State r c) :
    (activeTickets k r c).card ≤ 2 * (hits k A A).card := by
  have h : ((activeTickets k r c).filter (fun p : Ticket n k => ¬run p A = A)).card ≤
      (hits k A A).card := by
    refine card_le_card_of_injOn rev ?_ rev_inv.injective.injOn
    intro p hp
    exact mem_filter.mpr ⟨reverse_eligible (mem_filter.mp hp).1,reverse_run (mem_filter.mp hp).2⟩
  have hs := card_filter_add_card_filter_not (s := activeTickets k r c) (fun p : Ticket n k => run p A = A)
  unfold hits at *
  omega

theorem mass_sum (k : ℕ) (A : State r c) : (∑ B, mass k A B) = 1/2 := by
  by_cases hz : (activeTickets k r c).card = 0
  · simp [mass,hz]
  have ht : (∑ B, ((hits k A B).card : ℝ)) = (activeTickets k r c).card := by
    unfold hits
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp
  have hp : ((activeTickets k r c).card : ℝ) ≠ 0 := by exact_mod_cast hz
  simp only [mass,ite_eq_right hz,div_eq_mul_inv,← sum_mul,ht]
  field_simp

theorem mass_nn (k : ℕ) (A B : State r c) : 0 ≤ mass k A B := by
  unfold mass
  split
  · split <;> norm_num
  · positivity

theorem mass_hold (k : ℕ) (A : State r c) : 1/4 ≤ mass k A A := by
  unfold mass
  split
  · norm_num
  next h =>
    have hp : 0 < ((activeTickets k r c).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hh : ((activeTickets k r c).card : ℝ) ≤ 2 * (hits k A A).card := by
      exact_mod_cast hits_hold k A
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

theorem mass_rate (hne : A ≠ B) (k : ℕ) :
    mass k A B = if possible k A B then
      1 / (2 * ((activeTickets k r c).card : ℝ)) else 0 := by
  by_cases h : possible k A B
  · by_cases hz : (activeTickets k r c).card = 0
    · rw [mass,ite_eq_left hz,ite_eq_right hne,ite_eq_left h,hz,Nat.cast_zero,mul_zero,div_zero]
    · rw [mass,ite_eq_right hz,hits_eq hne,hits_one hne h,Nat.cast_one,ite_eq_left h]
  · rw [mass,ite_eq_right h,ite_eq_right hne,hits_eq hne,hits_zero hne h,Nat.cast_zero,zero_div]
    split <;> rfl

theorem mass_symm (k : ℕ) (A B : State r c) : mass k A B = mass k B A := by
  by_cases h : A = B
  · rw [h]
  · rw [mass_rate h, mass_rate (Ne.symm h), possible_symm]

theorem symm (A B : State r c) : P A B = P B A := by
  unfold P
  rw [mass_symm 2 A B,mass_symm 3 A B]

theorem stochastic (A : State r c) : (∑ B, P A B) = 1 := by
  simp only [P,sum_add_distrib,mass_sum]
  norm_num

theorem hold (A : State r c) : 1 ≤ 2 * P A A := by
  unfold P
  linarith [mass_hold 2 A, mass_hold 3 A]

def chain (r c : Margin n) : Chain (State r c) :=
  ⟨P,symm,stochastic,fun A B => add_nonneg (mass_nn _ A B) (mass_nn _ A B),hold⟩

/-- Deletion removes only zero-contribution tickets off the diagonal. -/
theorem mass_ge (k : ℕ) (hne : A ≠ B) : Unified.mass k A B ≤ mass k A B := by
  rw [Unified.mass_rate hne,mass_rate hne]
  split
  next h =>
    have hp : (0:ℝ) < (activeTickets k r c).card := by exact_mod_cast possible_nonempty h
    have hc : ((activeTickets k r c).card : ℝ) ≤ (Fintype.card (Ticket n k) : ℝ) := by
      exact_mod_cast card_le_univ _
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hc (by norm_num))
  · exact le_rfl

theorem off_ge (hne : A ≠ B) : Unified.P A B ≤ P A B :=
  add_le_add (mass_ge 2 hne) (mass_ge 3 hne)

theorem switch_lower (h : Switch A.val B.val) :
    1 / (4 * (n.choose 2:ℝ)^2) ≤ (chain r c).P A B :=
  (Unified.switch_rate h).symm.le.trans (off_ge (fun e => h.ne (congrArg Subtype.val e)))

theorem triangle_lower (h : Triangle A.val B.val) :
    1 / (24 * (n.choose 3:ℝ)^2) ≤ (chain r c).P A B :=
  (Unified.triangle_rate h).symm.le.trans (off_ge (fun e => h.ne (congrArg Subtype.val e)))
end Q8.Reduced
