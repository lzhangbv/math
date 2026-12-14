import DirectedKTV.VBTransfer
import DirectedKTV.VLBipKernel
import DirectedKTV.WUCircuit

/-! Public theorem statements for Directed KTV by Two-Sided Repair, Rev1.
The two different size parameters are explicit. The common conclusion
includes the least common mixing time, spectral gap and singleton case. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Moves DirectedMix Finset
open scoped Classical
variable {m n a b : ℕ}

/-- Theorem 2.1, with unused vertex labels permitted in the diagonal model. -/
theorem theorem21 {r c : Margin m} (hr : (Reduced.active r).card ≤ n)
    (hc : (Reduced.active c).card ≤ n) (f : State r c → ℝ) :
    variance f ≤ 40000 * (n:ℝ)^5 * dirichlet (fun U V => Switch U.val V.val) f +
      192 * (n:ℝ)^3 * dirichlet (fun U V => Triangle U.val V.val) f :=
  (walsh_comparison hr hc).normalized f

/-- Theorem 2.1 on the complete simple host. There are no chordless hexagons. -/
theorem theorem21_simple {d : Margin n} (f : Undir.State d → ℝ) :
    variance f ≤ 40000 * (n:ℝ)^5 * dirichlet Undir.Switch f :=
  normalize_four (A:=Undir.Switch) (n:=n) f (by
    simpa only [← mul_assoc] using Undir.SignCube.comparison f)

/-- Theorem 1.1 for the original reduced directed kernel J. -/
theorem directed_reduced (r c : Margin n) : Conclusion n (Reduced.chain r c) := by
  apply directed_conclusion
  apply walsh_comparison
  · simpa using card_le_univ (Reduced.active r)
  simpa using card_le_univ (Reduced.active c)

theorem theorem11 (r c : Margin n) : Conclusion n (J.chain r c) := by
  rw [J.chain_eq]
  exact directed_reduced r c

theorem directed_gap (r c : Margin n) (h : 1 < Fintype.card (State r c)) :
    1/(40000*(n:ℝ)^9) ≤ gap (J.chain r c) :=
  (theorem11 r c).gap_lower h

theorem directed_time (r c : Margin n) (ε : ℝ) (he : 0 < ε) (hu : ε < 1) :
    mixTime (J.chain r c) ε ≤
      ⌈40000 * (n:ℝ)^9 * (Real.log (Fintype.card (State r c))/2 + Real.log (1/ε))⌉₊ :=
  (theorem11 r c).bound ε he hu

theorem directed_quarter (r c : Margin n) :
    mixTime (J.chain r c) (1/4) ≤ 40000 * n^11 :=
  (theorem11 r c).quarter

/-- Corollary 1.2 on separate shores, including isolated vertices. -/
theorem bipartite {r c : Margin m} (s : Bip.Shores r c) :
    Conclusion (Bip.size s) (Bip.chain s) :=
  bip_conclusion s (walsh_comparison (Bip.row_le s) (Bip.col_le s))

theorem corollary12_bipartite (r : Margin a) (c : Margin b) :
    Conclusion (max a b) (Swap.chain (Bip.Rectangle.shores r c)) := by
  rw [Swap.chain_eq]
  simpa only [Bip.Rectangle.size_eq] using bipartite (Bip.Rectangle.shores r c)

/-- Corollary 1.2 for the lazy four-vertex kernel. -/
theorem corollary12_simple (d : Margin n) : Conclusion n (Undir.printed d) :=
  conclusion (Undir.SignCube.pi d) (Undir.Endgame.log_card d) (Undir.Rev.tiny d)
end Q8.Rev
