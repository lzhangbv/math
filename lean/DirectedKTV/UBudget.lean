import DirectedKTV.UBox
import DirectedKTV.UndirKernel

/-! The four exposed vertices have (8)₄ placements in the eight slots.
Only four free labels remain, including in records with repeated slots. -/
noncomputable section
namespace Undir.BoxTags
open Q8.Repair Q8.Kernel Finset
open Q8.Sharp (Box)
open scoped Classical
variable {n : ℕ} {d : Margin n} {U V : State d}

abbrev Slot := Fin 4 ⊕ Fin 4

def atSlot (b : Box n) : Slot → Fin n
  | .inl j => b.1 j
  | .inr j => b.2 j

theorem atSlot_injective : Function.Injective (@atSlot n) := by
  intro b b' h
  exact Prod.ext (funext fun j => congrFun h (.inl j)) (funext fun j => congrFun h (.inr j))

theorem slot_mem (b : Box n) (x : Fin n) : x ∈ pool b ↔ ∃ j, atSlot b j = x := by
  simp only [pool,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · exact ⟨.inl j,h⟩
    · exact ⟨.inr j,h⟩
  rintro ⟨j|j,h⟩
  · exact .inl ⟨j,h⟩
  · exact .inr ⟨j,h⟩

def matching (p : Quad n) := univ.filter (fun b : Box n => ∀ i, p i ∈ pool b)

theorem matching_card (p : Quad n) : (matching p).card ≤ 1680*n^4 := by
  have pos (s : ↥(matching p)) : ∃ e : Fin 4 ↪ Slot, ∀ i, atSlot s.val (e i) = p i := by
    have h : ∀ i, ∃ j, atSlot s.val j = p i := fun i =>
      (slot_mem _ _).mp ((mem_filter.mp s.property).2 i)
    choose e he using h
    have hi : Function.Injective e := by
      intro i j eq
      apply p.injective
      rw [← he,← he,eq]
    exact ⟨⟨e,hi⟩,he⟩
  choose e he using pos
  let rest (f : Fin 4 ↪ Slot) : ↥(Set.range f)ᶜ ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set,Fintype.card_range];simp [Slot])
  let enc (s : ↥(matching p)) : (Fin 4 ↪ Slot) × (Fin 4 → Fin n) :=
    (e s,fun j => atSlot s.val ((rest (e s)).symm j).val)
  have inj : Function.Injective enc := by
    intro s t eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    change e s = e t at h1
    apply Subtype.ext
    apply atSlot_injective
    funext j
    by_cases hj : j ∈ Set.range (e s)
    · obtain ⟨i,rfl⟩ := hj
      rw [he,h1,he]
    have g := congrFun h2 (rest (e s) ⟨j,hj⟩)
    change atSlot s.val ((rest (e s)).symm _).val = atSlot t.val ((rest (e t)).symm _).val at g
    rw [← h1] at g
    simpa using g
  have bound := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_coe,show Fintype.card Slot = 8 by simp [Slot],
    show Nat.descFactorial 8 4 = 1680 by decide] at bound
  exact bound

theorem priced (h : Switch U V) :
    ∃ m : Finset (Box n), (∀ b, Confined b U.val V.val → b ∈ m) ∧
      (m.card:ℝ) ≤ 1680*(n:ℝ)^4 := by
  obtain ⟨p,⟨ha,_,hb,_⟩,e⟩ := h
  refine ⟨matching p,?_,by exact_mod_cast matching_card p⟩
  intro b hb'
  have h02 := hb' (p 0) (p 2) (by rw [← e]; simp [toggle,Across,ha])
  have h13 := hb' (p 1) (p 3) (by rw [← e]; simp [toggle,Across,hb])
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  fin_cases i
  · exact h02.1
  · exact h13.1
  · exact h02.2
  · exact h13.2

private theorem bounds (h : Switch U V) :
    0 < (n.choose 4:ℝ) ∧ 24 * (n.choose 4:ℝ) ≤ (n:ℝ)^4 := by
  obtain ⟨p,_⟩ := h
  have hn : 4 ≤ n := by simpa using Fintype.card_le_of_injective p p.injective
  have he := Nat.descFactorial_le_pow n 4
  rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 4 = 24 by decide] at he
  exact ⟨by exact_mod_cast Nat.choose_pos hn,by exact_mod_cast he⟩

theorem plain_budget (h : Switch U V) : 1 ≤ (n:ℝ)^4 * (plain d).P U V := by
  obtain ⟨hp,hb⟩ := bounds h
  change 1 ≤ (n:ℝ)^4 * P U V
  rw [plain_rate h,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem printed_budget (h : Switch U V) : 1 ≤ (n:ℝ)^4 * (printed d).P U V := by
  obtain ⟨hp,hb⟩ := bounds h
  rw [printed_rate h,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

end Undir.BoxTags
