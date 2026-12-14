import DirectedKTV.Main

/-!
# Ordered pairs of disjoint perfect matchings

Section 6 of Erdős et al. (arXiv:1903.06600), steps (a) and (b).
Each ticket consists of two independent k-subsets and an ordered pair
of disjoint bijections between them. Equal labels on opposite shores
are permitted at the proposal stage.
-/
noncomputable section
namespace Q8.Unified
open Q8.Repair Q8.Kernel Finset
open scoped Classical
variable {n k : ℕ} {r c : Margin n}

abbrev Pick (n k : ℕ) := ↥(powersetCard k (univ : Finset (Fin n)))
abbrev Pair (I J : Type) := {fg : (I ≃ J) × (I ≃ J) // ∀ i, fg.1 i ≠ fg.2 i}
abbrev Ticket (n k : ℕ) := Σ p : Pick n k × Pick n k, Pair ↥p.1.val ↥p.2.val

theorem side_card (s : Pick n k) : Fintype.card ↥s.val = k := by
  rw [Fintype.card_coe]
  exact (mem_powersetCard.mp s.property).2

private def transport {I J I' J' : Type} (e : I ≃ I') (d : J ≃ J') :
    Pair I J ≃ Pair I' J' where
  toFun p := ⟨(e.symm.trans (p.val.1.trans d),e.symm.trans (p.val.2.trans d)),
    fun i h => p.property _ (d.injective h)⟩
  invFun p := ⟨(e.trans (p.val.1.trans d.symm),e.trans (p.val.2.trans d.symm)),
    fun i h => p.property _ (d.symm.injective h)⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp

theorem pair_count (s t : Pick n k) :
    Fintype.card (Pair ↥s.val ↥t.val) = Fintype.card (Pair (Fin k) (Fin k)) :=
  Fintype.card_congr (transport (Fintype.equivFinOfCardEq (side_card s))
    (Fintype.equivFinOfCardEq (side_card t)))

set_option maxHeartbeats 800000 in
theorem pairs_two : Fintype.card (Pair (Fin 2) (Fin 2)) = 2 := by decide +kernel

set_option maxHeartbeats 2200000 in
theorem pairs_three : Fintype.card (Pair (Fin 3) (Fin 3)) = 12 := by decide +kernel

theorem tickets (n k : ℕ) : Fintype.card (Ticket n k) =
    (n.choose k)^2 * Fintype.card (Pair (Fin k) (Fin k)) := by
  rw [Fintype.card_sigma]
  simp_rw [pair_count]
  simp [Fintype.card_prod,Pick,sq]

def rev (p : Ticket n k) : Ticket n k :=
  ⟨p.fst,⟨(p.snd.val.2,p.snd.val.1),fun i => (p.snd.property i).symm⟩⟩

theorem rev_inv : Function.Involutive (@rev n k) := by
  rintro ⟨⟨s,t⟩,⟨⟨f,g⟩,h⟩⟩
  rfl

def edge {s t : Finset (Fin n)} (f : ↥s ≃ ↥t) (i j : Fin n) :=
  ∃ h : i ∈ s, (f ⟨i,h⟩).val = j

abbrev old (p : Ticket n k) := edge p.snd.val.1
abbrev new (p : Ticket n k) := edge p.snd.val.2

theorem disjoint (p : Ticket n k) (i j : Fin n) : old p i j → ¬ new p i j := by
  rintro ⟨h,e⟩ ⟨_,f⟩
  exact p.snd.property ⟨i,h⟩ (Subtype.ext (e.trans f.symm))

theorem row_set (p : Ticket n k) (i : Fin n) :
    i ∈ p.fst.1.val ↔ ∃ j, old p i j :=
  ⟨fun h => ⟨_,h,rfl⟩, fun ⟨_,h,_⟩ => h⟩

theorem col_set (p : Ticket n k) (j : Fin n) :
    j ∈ p.fst.2.val ↔ ∃ i, old p i j := by
  constructor
  · intro h
    let f := p.snd.val.1
    exact ⟨(f.symm ⟨j,h⟩).val,(f.symm ⟨j,h⟩).property,
      congrArg Subtype.val (f.apply_symm_apply ⟨j,h⟩)⟩
  · rintro ⟨i,h,e⟩
    rw [← e]
    exact (p.snd.val.1 ⟨i,h⟩).property

private theorem graph_inj {s t : Finset (Fin n)} (f g : ↥s ≃ ↥t)
    (h : ∀ i j, edge f i j ↔ edge g i j) : f = g := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  obtain ⟨_,he⟩ := (h i (f i).val).mp ⟨i.property,rfl⟩
  exact he.symm

theorem ticket_ext {p q : Ticket n k}
    (ho : ∀ i j, old p i j ↔ old q i j) (hn : ∀ i j, new p i j ↔ new q i j) :
    p = q := by
  have hs : p.fst.1 = q.fst.1 := Subtype.ext (Finset.ext fun i => by
    rw [row_set p,row_set q]; exact exists_congr (ho i))
  have ht : p.fst.2 = q.fst.2 := Subtype.ext (Finset.ext fun j => by
    rw [col_set p,col_set q]; exact exists_congr (fun i => ho i j))
  rcases p with ⟨⟨s,t⟩,p⟩
  rcases q with ⟨⟨s',t'⟩,q⟩
  change s = s' at hs
  change t = t' at ht
  subst s' t'
  have : p = q := Subtype.ext (Prod.ext (graph_inj _ _ ho) (graph_inj _ _ hn))
  rw [this]
end Q8.Unified
