import DirectedKTV.UnifiedWitness

/-!
# Section 6 transition probabilities

Each of the two uniform branches has probability one half. No extra
laziness is inserted. Swapping the two matchings injects each successful
ticket into the failures, including for non-induced six-cycles.
-/
noncomputable section
namespace Q8.Unified
open Q8.Repair Q8.Kernel Q8.Moves Finset DirectedMix
open scoped Classical
variable {n k : ℕ} {r c : Margin n} {A B : State r c}

def hits (k : ℕ) (A B : State r c) : Finset (Ticket n k) :=
  univ.filter fun q => run q A = B

def possible (k : ℕ) (A B : State r c) := ∃ p : Ticket n k, Goes p A B

/-- Each accepted ticket is uniquely recovered from the two realizations. -/
theorem hits_one (hne : A ≠ B) (h : possible k A B) : (hits k A B).card = 1 := by
  obtain ⟨p,hp⟩ := h
  apply card_eq_one.mpr
  refine ⟨p,?_⟩
  ext q
  simp only [hits,mem_filter,mem_univ,true_and,mem_singleton,run_spec hne]
  exact ⟨fun hq => unique_ticket hq hp,fun eq => eq.symm ▸ hp⟩

theorem hits_zero (hne : A ≠ B) (h : ¬possible k A B) : (hits k A B).card = 0 :=
  card_eq_zero.mpr (eq_empty_of_forall_notMem fun p hp =>
    h ⟨p,(run_spec hne).mp (mem_filter.mp hp).2⟩)

theorem possible_symm : possible k A B ↔ possible k B A :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.rev⟩,fun ⟨_,h⟩ => ⟨_,h.rev⟩⟩

theorem same_size {l : ℕ} (h : possible k A B) (g : possible l A B) : k = l := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  have he : p.fst.1.val = q.fst.1.val := Finset.ext fun i => by
    rw [row_set p,row_set q]
    exact exists_congr fun j => (hp.del i j).trans (hq.del i j).symm
  have ha := side_card p.fst.1
  rw [he,side_card] at ha
  exact ha.symm

theorem hits_hold (k : ℕ) (A : State r c) :
    Fintype.card (Ticket n k) ≤ 2 * (hits k A A).card := by
  have h : (univ.filter (fun p : Ticket n k => ¬run p A = A)).card ≤
      (hits k A A).card := by
    refine card_le_card_of_injOn rev ?_ rev_inv.injective.injOn
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,reverse_run (mem_filter.mp hp).2⟩
  have hs := card_filter_add_card_filter_not (s := univ) (fun p : Ticket n k => run p A = A)
  rw [card_univ] at hs
  unfold hits at *
  omega

/-- Empty proposal sets contribute the entire branch mass to holding. -/
def mass (k : ℕ) (A B : State r c) : ℝ :=
  if Fintype.card (Ticket n k) = 0 then (if A = B then 1/2 else 0)
  else ((hits k A B).card : ℝ) / (2 * (Fintype.card (Ticket n k) : ℝ))

theorem mass_sum (k : ℕ) (A : State r c) : (∑ B, mass k A B) = 1/2 := by
  by_cases hz : Fintype.card (Ticket n k) = 0
  · simp [mass,hz]
  have ht : (∑ B, ((hits k A B).card : ℝ)) = Fintype.card (Ticket n k) := by
    unfold hits
    simp_rw [← sum_boole]
    rw [sum_comm]
    simp
  have hp : (Fintype.card (Ticket n k) : ℝ) ≠ 0 := by exact_mod_cast hz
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
    have hp : 0 < (Fintype.card (Ticket n k) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hh : (Fintype.card (Ticket n k) : ℝ) ≤ 2 * (hits k A A).card := by
      exact_mod_cast hits_hold k A
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

theorem mass_rate (hne : A ≠ B) (k : ℕ) :
    mass k A B = if possible k A B then
      1 / (2 * (Fintype.card (Ticket n k) : ℝ)) else 0 := by
  by_cases h : possible k A B
  · by_cases hz : Fintype.card (Ticket n k) = 0
    · rw [mass,ite_eq_left hz,ite_eq_right hne,ite_eq_left h,hz,Nat.cast_zero,mul_zero,div_zero]
    · rw [mass,ite_eq_right hz,hits_one hne h,Nat.cast_one,ite_eq_left h]
  · rw [mass,ite_eq_right h,ite_eq_right hne,hits_zero hne h,Nat.cast_zero,zero_div]
    split <;> rfl

theorem mass_symm (k : ℕ) (A B : State r c) : mass k A B = mass k B A := by
  by_cases h : A = B
  · rw [h]
  · rw [mass_rate h, mass_rate (Ne.symm h), possible_symm]

def P (A B : State r c) := mass 2 A B + mass 3 A B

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

/-- Equations (6.1) and (6.2), with the zero case for other transitions. -/
theorem off_diagonal (hne : A ≠ B) :
    P A B = (if possible 2 A B then 1 / (4 * (n.choose 2:ℝ)^2) else 0) +
      (if possible 3 A B then 1 / (24 * (n.choose 3:ℝ)^2) else 0) := by
  rw [P,mass_rate hne,mass_rate hne,tickets,tickets,pairs_two,pairs_three]
  push_cast
  rw [show 2 * ((n.choose 2:ℝ)^2 * 2) = 4 * (n.choose 2:ℝ)^2 by ring,
    show 2 * ((n.choose 3:ℝ)^2 * 12) = 24 * (n.choose 3:ℝ)^2 by ring]

theorem switch_rate (h : Switch A.val B.val) :
    (chain r c).P A B = 1 / (4 * (n.choose 2:ℝ)^2) := by
  have hne : A ≠ B := fun e => h.ne (congrArg Subtype.val e)
  have hs : possible 2 A B := switch_ticket h
  have ht : ¬possible 3 A B := fun g => (by decide : 2 ≠ 3) (same_size hs g)
  exact (off_diagonal hne).trans (by simp [hs,ht])

theorem triple_rate (hne : A ≠ B) (ht : possible 3 A B) :
    (chain r c).P A B = 1 / (24 * (n.choose 3:ℝ)^2) := by
  have hs : ¬possible 2 A B := fun g => (by decide : 2 ≠ 3) (same_size g ht)
  exact (off_diagonal hne).trans (by simp [hs,ht])

theorem triangle_rate (h : Triangle A.val B.val) :
    (chain r c).P A B = 1 / (24 * (n.choose 3:ℝ)^2) :=
  triple_rate (fun e => h.ne (congrArg Subtype.val e)) (triangle_ticket h)
end Q8.Unified
