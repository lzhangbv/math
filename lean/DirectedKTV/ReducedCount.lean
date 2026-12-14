import DirectedKTV.ReducedBase

/-! Count tickets after removal of zero-degree copies. The two shores
    may have different sizes and different labels. -/
noncomputable section
namespace Q8.Reduced
open Q8.Repair Q8.Kernel Q8.Unified Finset
open scoped Classical
variable {n k : ℕ}

def goodSides (k : ℕ) (r c : Margin n) : Finset (Pick n k × Pick n k) :=
  univ.filter fun z => z.1.val ⊆ active r ∧ z.2.val ⊆ active c

theorem sides_card (k : ℕ) (r c : Margin n) :
    (goodSides k r c).card = (active r).card.choose k * (active c).card.choose k := by
  rw [← card_powersetCard,← card_powersetCard,← card_product]
  refine card_bij (fun x _ => (x.1.val,x.2.val)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hr,hc⟩ := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hr,(mem_powersetCard.mp x.1.property).2⟩,
      mem_powersetCard.mpr ⟨hc,(mem_powersetCard.mp x.2.property).2⟩⟩
  · intro x _ y _ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · rintro ⟨s,t⟩ h
    obtain ⟨hs,ht⟩ := mem_product.mp h
    obtain ⟨hr,es⟩ := mem_powersetCard.mp hs
    obtain ⟨hc,et⟩ := mem_powersetCard.mp ht
    exact ⟨(⟨s,mem_powersetCard.mpr ⟨subset_univ _,es⟩⟩,
      ⟨t,mem_powersetCard.mpr ⟨subset_univ _,et⟩⟩),
      mem_filter.mpr ⟨mem_univ _,hr,hc⟩,rfl⟩

theorem choices (r c : Margin n) (x : Pick n k × Pick n k) :
    ((activeTickets k r c).filter fun p => p.fst = x).card =
      if x ∈ goodSides k r c then Fintype.card (Pair (Fin k) (Fin k)) else 0 := by
  have eq : ((activeTickets k r c).filter fun p => p.fst = x) =
      if x ∈ goodSides k r c then univ.filter (fun p : Ticket n k => p.fst = x) else ∅ := by
    have test (p : Ticket n k) (hp : p.fst = x) :
        p ∈ activeTickets k r c ↔ x ∈ goodSides k r c := by
      subst x
      exact ⟨fun e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩,
             fun e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩⟩
    split
    next h =>
      ext p
      rw [mem_filter,mem_filter]
      exact ⟨fun e => ⟨mem_univ _,e.2⟩, fun e => ⟨(test p e.2).mpr h,e.2⟩⟩
    next h =>
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hg,he⟩ := mem_filter.mp hp
      exact h ((test p he).mp hg)
  rw [eq]
  split
  · exact choices_per_pair _ _
  · rfl

theorem ticket_count (k : ℕ) (r c : Margin n) :
    (activeTickets k r c).card = (active r).card.choose k * (active c).card.choose k *
      Fintype.card (Pair (Fin k) (Fin k)) := by
  rw [card_eq_sum_ones,← sum_fiberwise _ (fun p : Ticket n k => p.fst)]
  simp_rw [← card_eq_sum_ones,choices]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sides_card,Nat.cast_id]

/-- The remainder of two disjoint perfect matchings in a 3-by-3
    block really is a third perfect matching. -/
private theorem third {I : Type} [Fintype I] (h : Fintype.card I = 3)
    (a b : I) (hne : a ≠ b) : ∃! c : I, a ≠ c ∧ b ≠ c := by
  classical
  have hc : (univ \ ({a,b} : Finset I)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,h,card_pair hne]
  obtain ⟨c,he⟩ := card_eq_one.mp hc
  have test (x : I) : (a ≠ x ∧ b ≠ x) ↔ x = c := by
    rw [← mem_singleton,← he]
    simp [ne_comm]
  exact ⟨c,(test c).mpr rfl,fun x hx => (test x).mp hx⟩

def freePosition (p : Ticket n 3) (x : ↥p.fst.1.val) (y : ↥p.fst.2.val) :=
  p.snd.val.1 x ≠ y ∧ p.snd.val.2 x ≠ y

theorem third_matching (p : Ticket n 3) :
    (∀ x, ∃! y, freePosition p x y) ∧ (∀ y, ∃! x, freePosition p x y) := by
  constructor
  · exact fun x => third (side_card p.fst.2) _ _ (p.snd.property x)
  · intro y
    let f := p.snd.val.1
    let g := p.snd.val.2
    have h : f.symm y ≠ g.symm y := by
      intro e
      apply p.snd.property (f.symm y)
      exact (f.apply_symm_apply y).trans (by rw [e]; exact (g.apply_symm_apply y).symm)
    have he (x) : freePosition p x y ↔ f.symm y ≠ x ∧ g.symm y ≠ x := by
      change (f x ≠ y ∧ g x ≠ y) ↔ _
      rw [Ne,Ne,Ne,Ne,Equiv.symm_apply_eq,Equiv.symm_apply_eq]
      exact and_congr (not_congr eq_comm) (not_congr eq_comm)
    simp_rw [he]
    exact third (side_card p.fst.1) _ _ h

theorem ready_iff {r c : Margin n} (p : Ticket n 3) (A : State r c) :
    Ready p A ↔ (∀ i j, old p i j → i ≠ j ∧ A.val i j = true) ∧
      (∀ i j, new p i j → i ≠ j ∧ A.val i j = false) ∧
      ∃ i, i ∈ p.fst.1.val ∧ i ∈ p.fst.2.val ∧ ¬ old p i i ∧ ¬ new p i i := by
  refine ⟨fun h => ⟨h.occupied,h.free,remaining h rfl⟩,?_⟩
  rintro ⟨h,g,i,hi,hj,_⟩
  exact ⟨fun _ => ⟨i,hi,hj⟩,h,g⟩
end Q8.Reduced
