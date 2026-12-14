import DirectedKTV.Assemble
import DirectedKTV.LoopErasure

namespace Q8.Assemble
open Repair DirectedMix

variable {n : ℕ} {r c : Margin n} {X Y : Table n} {D : List (Arc n)}

/-- Erasure preserves the original transition witnesses and the host-size bound. -/
theorem simple_path (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y) :
    ∃ (P : ℕ → Table n) (l : ℕ), P 0 = X ∧ P l = Y ∧ l ≤ 3*(n*(n-1))^2 ∧
      (∀ i < l, Witness r c X Y D (P i) (P (i+1))) ∧
      Set.InjOn (fun i => (P i,P (i+1))) ↑(Finset.range l) := by
  obtain ⟨P,l,hs,ht,hb,hw⟩ := bounded_path h hX hY
  obtain ⟨Q,m,h0,hm,hl,he,hinj⟩ := erase_loops P l
  refine ⟨Q,m,h0.trans hs,hm.trans ht,hl.trans hb,?_,hinj⟩
  intro i hi
  have hq : (Q i,Q (i+1)) ∈ edges Q m :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp (he _ hq)
  obtain ⟨hx,hy⟩ := Prod.mk.inj eq
  rw [← hx,← hy]
  exact hw j (Finset.mem_range.mp hj)

end Q8.Assemble
