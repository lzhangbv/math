import DirectedKTV.Routes

/-! Loop erasure preserves the original edges and their orientation. -/
namespace DirectedMix
open Finset
variable {S : Type} [DecidableEq S]

/-- A stronger version also gives injectivity of all vertices, including the endpoint. -/
theorem erase_repeated_vertices (p : ℕ → S) (len : ℕ) :
    ∃ (q : ℕ → S) (ℓ : ℕ), q 0 = p 0 ∧ q ℓ = p len ∧ ℓ ≤ len ∧
      (∀ e ∈ edges q ℓ, e ∈ edges p len) ∧
      (∀ i j, i ≤ ℓ → j ≤ ℓ → q i = q j → i = j) := by
  induction len using Nat.strong_induction_on generalizing p with
  | h len ih =>
    by_cases hrept : ∃ i j, i < j ∧ j ≤ len ∧ p i = p j
    · obtain ⟨i,j,ij,jl,he⟩ := hrept
      let m := len - (j-i)
      let q (k : ℕ) := if k ≤ i then p k else p (k+(j-i))
      have before (k : ℕ) (hk : k ≤ i) : q k = p k := by simp [q, hk]
      have after (k : ℕ) (hk : i ≤ k) : q k = p (k+(j-i)) := by
        rcases hk.eq_or_lt with heq | hlt
        · subst k
          rw [before i le_rfl, show i + (j-i) = j by omega, he]
        · simp [q, Nat.not_le.mpr hlt]
      have ml : m < len := by unfold m; omega
      obtain ⟨r,t,hstart,hend,ht,hedges,hinj⟩ := ih m ml q
      refine ⟨r,t,hstart.trans (before 0 (Nat.zero_le _)),?_,ht.trans ml.le,?_,hinj⟩
      · rw [hend, after m (by unfold m; omega), show m + (j-i) = len by unfold m; omega]
      · intro e he
        obtain ⟨k,hk,ek⟩ := mem_image.mp (hedges e he)
        have kl := mem_range.mp hk
        apply mem_image.mpr
        by_cases hi : k < i
        · refine ⟨k,mem_range.mpr (by omega),?_⟩
          rw [before k hi.le, before (k+1) hi] at ek
          exact ek
        · refine ⟨k+(j-i),mem_range.mpr (by unfold m at kl; omega),?_⟩
          rw [after k (by omega), after (k+1) (by omega),
            show k+1+(j-i) = k+(j-i)+1 by omega] at ek
          exact ek
    · refine ⟨p,len,rfl,rfl,le_rfl,fun _ h => h,?_⟩
      intro i j hi hj he
      rcases lt_trichotomy i j with h | h | h
      · exact (hrept ⟨i,j,h,hj,he⟩).elim
      · exact h
      · exact (hrept ⟨j,i,h,hi,he.symm⟩).elim

theorem erase_loops (p : ℕ → S) (len : ℕ) :
    ∃ (q : ℕ → S) (ℓ : ℕ), q 0 = p 0 ∧ q ℓ = p len ∧ ℓ ≤ len ∧
      (∀ e ∈ edges q ℓ, e ∈ edges p len) ∧
      Set.InjOn (fun i => (q i,q (i+1))) ↑(range ℓ) := by
  obtain ⟨q,ℓ,h₁,h₂,h₃,h₄,h₅⟩ := erase_repeated_vertices p len
  refine ⟨q,ℓ,h₁,h₂,h₃,h₄,?_⟩
  intro i hi j hj h
  exact h₅ i j (mem_range.mp hi).le (mem_range.mp hj).le (congrArg Prod.fst h)
end DirectedMix
