import DirectedKTV.OrbitBase
import DirectedKTV.Mask
import Mathlib.Data.Finset.Max

/-!
# Partition the difference into circuits in increasing order of least cell

The finite induction removes a whole component at a time. Its remainder is
closed under both pairing involutions. Comparisons with the active minimum
then identify earlier components without knowing the original colours.
-/
noncomputable section
namespace Q8.Partition
open Repair Incidence Orbit Assemble Finset
open scoped Classical

variable {n : ℕ} {r c : Margin n} {t : Index r c} {d : Arc n}
variable {D L F : List (Arc n)}

private def HasLabel (d : Arc n) (k : ℕ) :=
  ∃ x : Cell n, d.used x.1 x.2 ∧ (Mask.cellId n x).val = k

/-- The sentinel n² is used only for empty supports. -/
def key (d : Arc n) : ℕ :=
  if h : ∃ k, HasLabel d k then Nat.find h else n^2

theorem key_le (d : Arc n) : key d ≤ n^2 := by
  unfold key
  split
  · rename_i h
    obtain ⟨x,_,he⟩ := Nat.find_spec h
    exact he ▸ (Mask.cellId n x).isLt.le
  · exact le_rfl

theorem key_spec {x : Cell n} (hx : d.used x.1 x.2) :
    (∃ y : Cell n, d.used y.1 y.2 ∧ (Mask.cellId n y).val = key d) ∧
    key d ≤ (Mask.cellId n x).val := by
  have h : ∃ k, HasLabel d k := ⟨_,x,hx,rfl⟩
  unfold key
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h,Nat.find_min' h ⟨x,hx,rfl⟩⟩

theorem key_eq {x : Cell n} (hx : d.used x.1 x.2)
    (hm : ∀ y : Cell n, d.used y.1 y.2 → Mask.cellId n x ≤ Mask.cellId n y) :
    (Mask.cellId n x).val = key d := by
  obtain ⟨⟨y,hy,he⟩,hle⟩ := key_spec (x:=x) hx
  exact Nat.le_antisymm (he ▸ (show (Mask.cellId n x).val ≤ (Mask.cellId n y).val from hm y hy)) hle

structure Ordered (t : Index r c) (D : List (Arc n)) : Prop where
  plan : Plan t.fst.1.val t.fst.2.val c D
  linked : ∀ d ∈ D, Linked t d
  component : ∀ d ∈ D, ∀ x : Cell n, d.used x.1 x.2 →
    ∀ y : Cell n, d.used y.1 y.2 ↔ Reach t x y
  sorted : D.Pairwise (fun d e => key d < key e)

theorem Ordered.closed (h : Ordered t D) (hd : d ∈ D) (x : Cell n) (hx : d.used x.1 x.2) :
    d.used (rm t x).1 (rm t x).2 ∧ d.used (cm t x).1 (cm t x).2 :=
  ⟨(h.component d hd x hx _).mpr (Reach.row t x), (h.component d hd x hx _).mpr (Reach.col t x)⟩

theorem Ordered.constant (h : Ordered t D) (hd : d ∈ D) (f : Cell n → Bool)
    (hr : ∀ x, f (rm t x) = f x) (hc : ∀ x, f (cm t x) = f x)
    {x y : Cell n} (hx : d.used x.1 x.2) (hy : d.used y.1 y.2) : f x = f y :=
  ((h.component d hd x hx y).mp hy) (fun z => f x = f z)
    (fun z hz => hz.trans (hr z).symm) (fun z hz => hz.trans (hc z).symm) rfl

theorem diff_iff (t : Index r c) (i j : Fin n) :
    H t.fst i j = true ↔ t.fst.1.val i j ≠ t.fst.2.val i j := by
  unfold H delta
  cases t.fst.1.val i j <;> cases t.fst.2.val i j <;> decide

theorem Ordered.threshold (h : Ordered t D) (eq : D = L ++ d :: F) (x : Cell n)
    (hx : H t.fst x.1 x.2 = true)
    (hmin : ∀ y : Cell n, Reach t x y → Mask.cellId n x ≤ Mask.cellId n y) :
    (covered L x.1 x.2 ↔ (Mask.cellId n x).val < key d) ∧
    (d.used x.1 x.2 ↔ (Mask.cellId n x).val = key d) := by
  have hs := h.sorted
  rw [eq, List.pairwise_append, List.pairwise_cons] at hs
  have into (e : Arc n) (he : e ∈ D) (hu : e.used x.1 x.2) :
      (Mask.cellId n x).val = key e :=
    key_eq (x:=x) hu fun y hy => hmin y ((h.component e he x hu y).mp hy)
  have forward (hc : covered L x.1 x.2) : (Mask.cellId n x).val < key d := by
    obtain ⟨e,he,hu⟩ := hc
    rw [into e (by simp [eq,he]) hu]
    exact hs.2.2 e he d (by simp)
  have active (hu : d.used x.1 x.2) : (Mask.cellId n x).val = key d :=
    into d (by simp [eq]) hu
  obtain ⟨e,he,hu⟩ := h.plan.cover x.1 x.2 ((diff_iff t _ _).mp hx)
  have ek := into e he hu
  rw [eq, List.mem_append, List.mem_cons] at he
  refine ⟨⟨forward, ?_⟩,⟨active,?_⟩⟩
  · intro hl
    rcases he with hL | rfl | hF
    · exact ⟨e,hL,hu⟩
    · omega
    · have hlt := hs.2.1.1 e hF
      omega
  · intro hd
    rcases he with hL | rfl | hF
    · have hlt := forward ⟨e,hL,hu⟩
      omega
    · exact hu
    · have hlt := hs.2.1.1 e hF
      omega

/-- Information needed for induction on a closed set of remaining cells. -/
private structure Piece (t : Index r c) (s : Finset (Cell n)) (d : Arc n) : Prop where
  valid : ValidArc t.fst.1.val t.fst.2.val c d
  linked : Linked t d
  located : ∀ x : Cell n, d.used x.1 x.2 → x ∈ s
  inhabited : ∃ x : Cell n, d.used x.1 x.2
  component : ∀ x : Cell n, d.used x.1 x.2 → ∀ y : Cell n, d.used y.1 y.2 ↔ Reach t x y

private structure Pieces (t : Index r c) (s : Finset (Cell n)) (D : List (Arc n)) : Prop where
  each : ∀ d ∈ D, Piece t s d
  sep : D.Pairwise Separate
  sorted : D.Pairwise (fun d e => key d < key e)
  cover : ∀ x ∈ s, covered D x.1 x.2

private theorem pieces_exist (t : Index r c)
    (mkArc : ∀ x : Cell n, H t.fst x.1 x.2 = true →
      ∃ d : Arc n, ValidArc t.fst.1.val t.fst.2.val c d ∧
        (∀ i j, d.used i j ↔ Reach t x (i,j)) ∧ Linked t d)
    (s : Finset (Cell n))
    (diff : ∀ x ∈ s, H t.fst x.1 x.2 = true)
    (closed : ∀ x ∈ s, ∀ y : Cell n, Reach t x y → y ∈ s) :
    ∃ D, Pieces t s D := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hne : s.Nonempty
    · obtain ⟨x,hx,hmin⟩ := s.exists_min_image (Mask.cellId n) hne
      obtain ⟨d,hv,hu,hl⟩ := mkArc x (diff x hx)
      have hd : d.used x.1 x.2 := (hu _ _).mpr (Reach.refl _ _)
      have hdPiece : Piece t s d := by
        refine ⟨hv,hl,fun y hy => closed x hx y ((hu _ _).mp hy),⟨x,hd⟩,?_⟩
        intro u hdu v
        have hxu : Reach t x u := (hu _ _).mp hdu
        rw [hu]
        exact ⟨fun hxv => hxu.symm.trans hxv, fun huv => hxu.trans huv⟩
      let rest := s.filter fun y => ¬d.used y.1 y.2
      have sub : rest ⊆ s := filter_subset _ _
      have proper : rest ⊂ s := by
        apply (ssubset_iff_of_subset sub).mpr
        exact ⟨x,hx,fun h => (mem_filter.mp h).2 hd⟩
      have restClosed (u : Cell n) (hru : u ∈ rest) (v : Cell n) (huv : Reach t u v) :
          v ∈ rest := by
        refine mem_filter.mpr ⟨closed u (sub hru) v huv,?_⟩
        intro hdv
        exact (mem_filter.mp hru).2 ((hdPiece.component v hdv u).mpr huv.symm)
      obtain ⟨D,hD⟩ := ih rest proper (fun y hy => diff y (sub hy)) restClosed
      have not_d (e : Arc n) (he : e ∈ D) (y : Cell n) (hey : e.used y.1 y.2) :
          ¬d.used y.1 y.2 :=
        (mem_filter.mp ((hD.each e he).located y hey)).2
      have kd : (Mask.cellId n x).val = key d :=
        key_eq (x:=x) hd fun y hy => hmin y (hdPiece.located y hy)
      refine ⟨d :: D, ?_, List.pairwise_cons.mpr ⟨?_,hD.sep⟩,
        List.pairwise_cons.mpr ⟨?_,hD.sorted⟩, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hdPiece
        · have old := hD.each e htail
          exact ⟨old.valid,old.linked,fun y hy => sub (old.located y hy),
            old.inhabited,old.component⟩
      · intro e he i j h₁ h₂
        exact not_d e he (i,j) h₂ h₁
      · intro e he
        obtain ⟨z,hz⟩ := (hD.each e he).inhabited
        obtain ⟨⟨y,hy,ky⟩,_⟩ := key_spec (x:=z) hz
        have hle : (Mask.cellId n x).val ≤ (Mask.cellId n y).val :=
          hmin y (sub ((hD.each e he).located y hy))
        have hne : (Mask.cellId n x).val ≠ (Mask.cellId n y).val := by
          intro heq
          have hxy := (Mask.cellId n).injective (Fin.ext heq)
          exact not_d e he y hy (hxy ▸ hd)
        omega
      · intro y hy
        by_cases hdy : d.used y.1 y.2
        · exact ⟨d,List.mem_cons_self,hdy⟩
        · obtain ⟨e,he,hey⟩ := hD.cover y (mem_filter.mpr ⟨hy,hdy⟩)
          exact ⟨e,List.mem_cons_of_mem _ he,hey⟩
    · exact ⟨[], by simp [Pieces.mk, not_nonempty_iff_eq_empty.mp hne]⟩

/-- Given the single-orbit construction, remove the least remaining
component at every stage. The empty difference gives the empty plan. -/
theorem ordered_exists (t : Index r c)
    (mkArc : ∀ x : Cell n, H t.fst x.1 x.2 = true →
      ∃ d : Arc n, ValidArc t.fst.1.val t.fst.2.val c d ∧
        (∀ i j, d.used i j ↔ Reach t x (i,j)) ∧ Linked t d) :
    ∃ D, Ordered t D := by
  let s := univ.filter fun x : Cell n => H t.fst x.1 x.2 = true
  have mem (x : Cell n) : x ∈ s ↔ H t.fst x.1 x.2 = true := by simp [s]
  have closed (x : Cell n) (hx : x ∈ s) (y : Cell n) (hy : Reach t x y) : y ∈ s := by
    apply (mem y).mpr
    exact hy (fun z => H t.fst z.1 z.2 = true)
      (fun z hz => atCell_mem t (.inl z.1) z.2 hz)
      (fun z hz => atCell_mem t (.inr z.2) z.1 hz) ((mem x).mp hx)
  obtain ⟨D,hD⟩ := pieces_exist t mkArc s (fun x => (mem x).mp) closed
  refine ⟨D, ⟨fun d hd => (hD.each d hd).valid, hD.sep, ?_⟩,
    fun d hd => (hD.each d hd).linked, fun d hd => (hD.each d hd).component, hD.sorted⟩
  intro i j hd
  exact hD.cover (i,j) ((mem (i,j)).mpr ((diff_iff t i j).mpr hd))

end Q8.Partition
