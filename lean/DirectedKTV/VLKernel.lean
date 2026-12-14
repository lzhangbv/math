import DirectedKTV.ReducedRates

/-! ## Rev1 §6.1. Exact directed proposal law, including holding probabilities

The two active subsets are drawn independently. Only after these draws do we
sample an ordered pair of disjoint perfect matchings. A triple ticket needs
one diagonal position in the remaining matching, not necessarily three.
No rejection is resampled. -/
noncomputable section
namespace Q8.Rev.J
open Kernel Repair Unified Reduced Finset
open scoped Classical

variable {n k : ℕ} {r c : Margin n}

/-- The four failure modes, before any attempt to exchange the matchings. -/
def rejected (p : Ticket n k) (A : State r c) : Prop :=
  (∃ i, old p i i ∨ new p i i) ∨
  (∃ i j, old p i j ∧ A.val i j = false) ∨
  (∃ i j, new p i j ∧ A.val i j = true) ∨
  (k = 3 ∧ ∀ i, i ∈ p.fst.1.val → i ∈ p.fst.2.val → old p i i ∨ new p i i)

theorem rejected_iff (p : Ticket n k) (A : State r c) :
    rejected p A ↔ ¬ Ready p A := by
  constructor
  · rintro (⟨i,h|h⟩|⟨i,j,h,hf⟩|⟨i,j,h,ht⟩|⟨e,g⟩) a
    · exact (a.occupied i i h).1 rfl
    · exact (a.free i i h).1 rfl
    · simp [(a.occupied i j h).2] at hf
    · simp [(a.free i j h).2] at ht
    obtain ⟨i,hi,hj,ho,hn⟩ := remaining a e
    exact (g i hi hj).elim ho hn
  · intro h
    by_contra g
    apply h
    refine ⟨fun e => ?_,fun i j u => ?_,fun i j u => ?_⟩
    · by_contra hg
      apply g
      exact .inr (.inr (.inr ⟨e,fun i hi hj => (hg ⟨i,hi,hj⟩).elim⟩))
    · exact ⟨fun e => g (.inl ⟨i,.inl (e ▸ u : old p i i)⟩),
        Bool.eq_true_of_not_eq_false fun f => g (.inr (.inl ⟨i,j,u,f⟩))⟩
    · exact ⟨fun e => g (.inl ⟨i,.inr (e ▸ u : new p i i)⟩),
        Bool.eq_false_of_not_eq_true fun f => g (.inr (.inr (.inl ⟨i,j,u,f⟩)))⟩

theorem stays_iff (hk : 0 < k) (p : Ticket n k) (A : State r c) :
    run p A = A ↔ rejected p A := by
  rw [rejected_iff]
  by_cases h : Ready p A
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < p.fst.1.val.card by
      rw [(mem_powersetCard.mp p.fst.1.property).2]; exact hk)
    obtain ⟨j,u⟩ := (row_set p i).mp hi
    have d : run p A ≠ A := by
      intro e
      have eq := congrArg (fun X : State r c => X.val i j) e
      simp [run,h,update,u,(h.occupied i j u).2] at eq
    simp [d,h]
  simp [run,h]

def picks (k : ℕ) (r : Margin n) : Finset (Pick n k) :=
  univ.filter fun s => s.val ⊆ active r

theorem picks_card (k : ℕ) (r : Margin n) :
    (picks k r).card = (active r).card.choose k := by
  rw [← card_powersetCard]
  refine card_bij (fun s _ => s.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2,(mem_powersetCard.mp s.property).2⟩
  · intro s hs
    obtain ⟨h,e⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s,mem_powersetCard.mpr ⟨subset_univ _,e⟩⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- Conditional expectation given the branch. The fallback is the prescribed
outcome when at least one of the two subsets cannot be drawn. -/
def draw (k : ℕ) (r c : Margin n) (fallback : ℝ) (f : Ticket n k → ℝ) : ℝ :=
  if (active r).card < k ∨ (active c).card < k then fallback else
    (∑ s ∈ picks k r, (∑ t ∈ picks k c,
      (∑ g : Pair ↥s.val ↥t.val, f ⟨(s,t),g⟩) / (Fintype.card (Pair ↥s.val ↥t.val):ℝ)) /
        (picks k c).card) / (picks k r).card

private theorem sum_active (k : ℕ) (r c : Margin n) (f : Ticket n k → ℝ) :
    (∑ s ∈ picks k r, ∑ t ∈ picks k c, ∑ g : Pair ↥s.val ↥t.val, f ⟨(s,t),g⟩) =
      ∑ p ∈ activeTickets k r c, f p := by
  rw [activeTickets,sum_filter,Fintype.sum_sigma,Fintype.sum_prod_type,picks,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [picks,sum_filter]
  by_cases h : s.val ⊆ active r
  · simp only [Eligible,h,true_and,ite_true,sum_ite_irrel,sum_const_zero]
  simp [Eligible,h]

theorem unavailable (hk : k = 2 ∨ k = 3) (r c : Margin n) :
    (activeTickets k r c).card = 0 ↔ (active r).card < k ∨ (active c).card < k := by
  rw [ticket_count]
  have hc : 0 < Fintype.card (Pair (Fin k) (Fin k)) := by
    rcases hk with rfl|rfl
    · rw [pairs_two]; norm_num
    · rw [pairs_three]; norm_num
  constructor
  · contrapose!
    rintro ⟨a,b⟩
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos a) (Nat.choose_pos b)) hc)
  · rintro (a|b) <;> simp [Nat.choose_eq_zero_of_lt ‹_›]

theorem draw_eq (hk : k = 2 ∨ k = 3) (r c : Margin n) (b : ℝ) (f : Ticket n k → ℝ) :
    draw k r c b f = if (activeTickets k r c).card = 0 then b else
      (∑ p ∈ activeTickets k r c, f p) / (activeTickets k r c).card := by
  simp only [draw,←unavailable hk]
  split
  · rfl
  rw [←sum_active,ticket_count,picks_card,picks_card]
  simp_rw [pair_count,div_eq_mul_inv,←sum_mul]
  push_cast
  simp only [mul_inv_rev]
  ring

def outcome (p : Ticket n k) (A : State r c) : Table n :=
  if rejected p A then A.val else update p A

theorem outcome_eq (p : Ticket n k) (A : State r c) :
    outcome p A = (run p A).val := by
  by_cases h : Ready p A <;> simp [outcome,rejected_iff,run,h]

def branch (k : ℕ) (A B : State r c) : ℝ :=
  draw k r c (if A = B then 1 else 0) fun p => if outcome p A = B.val then 1 else 0

def probability (A B : State r c) : ℝ := (branch 2 A B + branch 3 A B) / 2

theorem branch_eq (hk : k = 2 ∨ k = 3) (A B : State r c) :
    branch k A B / 2 = Reduced.mass k A B := by
  rw [branch,draw_eq hk,Reduced.mass]
  split
  · split <;> norm_num
  simp_rw [outcome_eq,Subtype.val_inj]
  rw [sum_boole]
  simp only [Reduced.hits,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Full transition law of the independent three-stage experiment, including
both diagonal and off-diagonal entries. No lower bound on n or the support. -/
theorem probability_eq (A B : State r c) :
    probability A B = (Reduced.chain r c).P A B := by
  rw [probability,add_div,branch_eq (.inl rfl),branch_eq (.inr rfl)]
  rfl

theorem branch_hold (hk : 0 < k) (A : State r c) :
    branch k A A = draw k r c 1 (fun p => if rejected p A then 1 else 0) := by
  simp only [branch,ite_true,outcome_eq,Subtype.val_inj,stays_iff hk]

theorem hold_eq (A : State r c) :
    (Reduced.chain r c).P A A =
      (draw 2 r c 1 (fun p => if rejected p A then 1 else 0) +
       draw 3 r c 1 (fun p => if rejected p A then 1 else 0)) / 2 := by
  rw [←probability_eq,probability,branch_hold (by decide : 0 < 2),branch_hold (by decide : 0 < 3)]

theorem no_draw (A B : State r c) (h : (active r).card < k ∨ (active c).card < k) :
    branch k A B = if A = B then 1 else 0 := by
  simp [branch,draw,h]

theorem tiny (hn : n < 3) (A B : State r c) :
    probability A B = 1 := by
  have h : Subsingleton (State r c) := ⟨Q8.tiny hn⟩
  rw [probability_eq]
  have hs := (Reduced.chain r c).row A
  simpa [show (univ : Finset (State r c)) = {B} by ext X; simp [Subsingleton.elim X B]] using hs

/-- Package the experiment as a chain so that all iterates and spectral
statements transfer by rewriting the whole object. -/
def chain (r c : Margin n) : DirectedMix.Chain (State r c) where
  P := probability
  symm := by
    intro A B
    rw [probability_eq,probability_eq]
    exact (Reduced.chain r c).symm _ _
  row := by
    intro A
    simp only [probability_eq]
    exact (Reduced.chain r c).row _
  nn := by
    intro A B
    rw [probability_eq]
    exact (Reduced.chain r c).nn _ _
  hold := by
    intro A
    rw [probability_eq]
    exact (Reduced.chain r c).hold _

theorem chain_eq (r c : Margin n) : chain r c = Reduced.chain r c := by
  unfold chain Reduced.chain
  congr 1
  funext A B
  exact probability_eq A B

end Q8.Rev.J
