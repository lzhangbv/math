import DirectedKTV.UnifiedMoves

/-! # Every directed switch and induced triangle reversal has a ticket -/
noncomputable section
namespace Q8.Unified
open Q8.Repair Q8.Kernel Q8.Moves Finset
open scoped Classical
variable {n k : ℕ} {r c : Margin n} {A B : State r c}

private theorem build (s t : Finset (Fin n)) (hs : s.card = k) (ht : t.card = k)
    (hc : k = 3 → ∃ i, i ∈ s ∧ i ∈ t)
    (f g : Fin n → Fin n) (hf : ∀ i ∈ s, f i ∈ t) (hg : ∀ i ∈ s, g i ∈ t)
    (hfi : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j)
    (hgi : ∀ i ∈ s, ∀ j ∈ s, g i = g j → i = j)
    (hd : ∀ i ∈ s, f i ≠ g i)
    (ho : ∀ i j, (i ∈ s ∧ f i = j) ↔ A.val i j = true ∧ B.val i j = false)
    (hn : ∀ i j, (i ∈ s ∧ g i = j) ↔ A.val i j = false ∧ B.val i j = true) :
    ∃ p : Ticket n k, Goes p A B := by
  have bij (u : Fin n → Fin n) (hu : ∀ i ∈ s, u i ∈ t)
      (hi : ∀ i ∈ s, ∀ j ∈ s, u i = u j → i = j) :
      Function.Bijective (fun i : ↥s => (⟨u i,hu _ i.property⟩ : ↥t)) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [hs,ht]⟩
    intro i j eq
    exact Subtype.ext (hi _ i.property _ j.property (congrArg Subtype.val eq))
  let F := Equiv.ofBijective _ (bij f hf hfi)
  let G := Equiv.ofBijective _ (bij g hg hgi)
  let S : Pick n k := ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hs⟩⟩
  let T : Pick n k := ⟨t,mem_powersetCard.mpr ⟨subset_univ _,ht⟩⟩
  let p : Ticket n k := ⟨(S,T),⟨(F,G),fun i he => hd _ i.property (congrArg Subtype.val he)⟩⟩
  refine ⟨p,hc,?_,?_⟩
  · intro i j
    rw [← ho]
    exact ⟨fun ⟨h,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨h,e⟩⟩
  · intro i j
    rw [← hn]
    exact ⟨fun ⟨h,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨h,e⟩⟩

theorem switch_ticket (h : Switch A.val B.val) : ∃ p : Ticket n 2, Goes p A B := by
  obtain ⟨i,j,a,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,he⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [h₁] at h₄
  have ab : a ≠ b := by rintro rfl; simp [h₁] at h₂
  let f (x : Fin n) := if x = i then a else b
  let g (x : Fin n) := if x = i then b else a
  refine build {i,j} {a,b} (by simp [ij]) (by simp [ab]) (by simp)
    f g ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mem_insert,mem_singleton,f]; grind
  · simp only [mem_insert,mem_singleton,g]; grind
  · simp only [mem_insert,mem_singleton,f]; grind
  · simp only [mem_insert,mem_singleton,g]; grind
  · simp only [mem_insert,mem_singleton,f,g]; grind
  · intro x y
    simp only [mem_insert,mem_singleton,f]
    by_cases e : (x = i ∨ x = j) ∧ (y = a ∨ y = b)
    · grind
    · have eq := he x y e
      grind
  · intro x y
    simp only [mem_insert,mem_singleton,g]
    by_cases e : (x = i ∨ x = j) ∧ (y = a ∨ y = b)
    · grind
    · have eq := he x y e
      grind

theorem triangle_ticket (h : Triangle A.val B.val) : ∃ p : Ticket n 3, Goes p A B := by
  obtain ⟨i,j,k,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at h₁
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at h₂
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at h₃
  let f (x : Fin n) := if x = i then j else if x = j then k else i
  let g (x : Fin n) := if x = i then k else if x = j then i else j
  have sz : ({i,j,k} : Finset (Fin n)).card = 3 := by simp [ij,jk,ki.symm]
  refine build {i,j,k} {i,j,k} sz sz (fun _ => ⟨i,by simp⟩)
    f g ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mem_insert,mem_singleton,f]; grind
  · simp only [mem_insert,mem_singleton,g]; grind
  · simp only [mem_insert,mem_singleton,f]; grind
  · simp only [mem_insert,mem_singleton,g]; grind
  · simp only [mem_insert,mem_singleton,f,g]; grind
  · intro x y
    simp only [mem_insert,mem_singleton,f]
    by_cases e : (x = i ∨ x = j ∨ x = k) ∧ (y = i ∨ y = j ∨ y = k) ∧ x ≠ y
    · grind
    · have eq := he x y e
      grind
  · intro x y
    simp only [mem_insert,mem_singleton,g]
    by_cases e : (x = i ∨ x = j ∨ x = k) ∧ (y = i ∨ y = j ∨ y = k) ∧ x ≠ y
    · grind
    · have eq := he x y e
      grind
end Q8.Unified
