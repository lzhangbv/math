import DirectedKTV.Ledger

/-! A used k-move specifies k entries of both slot arrays. The remaining
    table within the box is determined by six bits and its margins. -/
noncomputable section
namespace Q8.Sharp
open Repair Kernel Finset
open scoped Classical
variable {n k : ℕ} {r c : Margin n}

def arrays (a : Fin k ↪ Fin n) := univ.filter fun s : Slots n => ∀ i, Has s (a i)

theorem arrays_card (a : Fin k ↪ Fin n) :
    (arrays a).card ≤ Nat.descFactorial 4 k * n^(4-k) := by
  have pos (s : ↥(arrays a)) : ∃ e : Fin k ↪ Fin 4, ∀ i, s.val (e i) = a i := by
    have h : ∀ i, ∃ j, s.val j = a i := (mem_filter.mp s.property).2
    choose e he using h
    have hi : Function.Injective e := by
      intro i j eq
      apply a.injective
      rw [← he,← he,eq]
    exact ⟨⟨e,hi⟩,he⟩
  choose e he using pos
  let rest (f : Fin k ↪ Fin 4) : ↥(Set.range f)ᶜ ≃ Fin (4-k) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set,Fintype.card_range];simp)
  let enc (s : ↥(arrays a)) : (Fin k ↪ Fin 4) × (Fin (4-k) → Fin n) :=
    (e s,fun j => s.val ((rest (e s)).symm j).val)
  have inj : Function.Injective enc := by
    intro s t eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    change e s = e t at h1
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ Set.range (e s)
    · obtain ⟨i,rfl⟩ := hj
      rw [he,h1,he]
    have g := congrFun h2 (rest (e s) ⟨j,hj⟩)
    change s.val ((rest (e s)).symm _).val = t.val ((rest (e t)).symm _).val at g
    rw [← h1] at g
    simpa using g
  have bound := Fintype.card_le_of_injective enc inj
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe] using bound

abbrev Bits6 := Bool × Bool × Bool × Bool × Bool × Bool
def six (b : Box n) (Z : Table n) : Bits6 :=
  let u := fun i j => Z (b.1 i) (b.2 j)
  (u 0 2,u 1 0,u 1 1,u 2 0,u 2 1,u 2 2)

private theorem recover_one {f g : Fin n → Bool} (j : Fin n)
    (eq : (∑ l,(f l).toNat) = ∑ l,(g l).toNat)
    (off : ∀ l, l ≠ j → f l = g l) : f j = g j := by
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun l => (g l).toNat) (mem_univ j)] at eq
  have h := sum_congr (s₁:=univ.erase j) rfl (fun l hl => congrArg Bool.toNat (off l (mem_erase.mp hl).1))
  rw [h] at eq
  have := Nat.add_left_cancel eq
  revert this; cases f j <;> cases g j <;> decide

theorem restore {U V : State r c} {t s : Incidence.Index r c} {a d : Data n}
    (h : Valid a U V t) (g : Valid d U V s)
    (hb : a.b = d.b) (hZ : six a.b a.Z = six d.b d.Z) : a.Z = d.Z := by
  have outside (i j : Fin n) (ne : a.Z i j ≠ d.Z i j) :
      Has a.b.1 i ∧ Has a.b.2 j := by
    by_cases hx : U.val i j = a.Z i j
    · have diff : U.val i j ≠ d.Z i j := by rwa [hx]
      rw [hb]
      exact g.inside i j diff
    exact h.inside i j hx
  have sm := g.small
  have sm' := h.small
  have hr := g.raw
  rw [← hb] at hZ sm hr
  unfold known at sm sm'
  simp only [six, Prod.mk.injEq] at hZ
  have core (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) :
      a.Z (a.b.1 i) (a.b.2 j) = d.Z (a.b.1 i) (a.b.2 j) := by
    have split (k : Fin 4) (hk : k ≠ 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases split i hi with rfl|rfl|rfl <;> rcases split j hj with rfl|rfl|rfl <;> grind
  have rows (i : Fin 4) (hi : i ≠ 3) (j : Fin n) : a.Z (a.b.1 i) j = d.Z (a.b.1 i) j := by
    have apart (k : Fin n) (hk : k ≠ a.b.2 3) : a.Z (a.b.1 i) k = d.Z (a.b.1 i) k := by
      by_contra ne
      obtain ⟨l,rfl⟩ := (outside _ _ ne).2
      exact ne (core i l hi (by rintro rfl; contradiction))
    by_cases e : j = a.b.2 3
    · subst j
      exact recover_one (f:=a.Z _) (g:=d.Z _) _ ((h.raw.rows _).trans (hr.rows _).symm) apart
    exact apart _ e
  funext i j
  have apart (k : Fin n) (hk : k ≠ a.b.1 3) : a.Z k j = d.Z k j := by
    by_contra ne
    obtain ⟨l,rfl⟩ := (outside _ _ ne).1
    exact ne (rows l (by rintro rfl; contradiction) j)
  by_cases e : i = a.b.1 3
  · subst i
    have eq := Nat.add_right_cancel ((h.raw.cols j).trans (hr.cols j).symm)
    exact recover_one (f:=fun k => a.Z k j) (g:=fun k => d.Z k j) _ eq apart
  exact apart _ e
end Q8.Sharp
