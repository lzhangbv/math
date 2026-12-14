import DirectedKTV.Assemble

/-! Which cells are toggled at a given corner of the active circuit? -/

namespace Q8.Assemble
open Grid Bridge Intervals Repair Classical

variable {n : ℕ} {c : Margin n} {X Y : Table n}
variable {d e : Arc n} {D L F : List (Arc n)} {w : Corner}

def Arc.chosen (d : Arc n) (w : Corner) (i j : Fin n) :=
  Uses d.S w.1 i j ∨ Uses d.T w.2 i j

theorem Arc.chosen_used {i j : Fin n} (hw : Inside d.p d.q w)
    (h : d.chosen w i j) : d.used i j := by
  rcases h with ⟨k,hk,ht⟩ | ⟨k,hk,ht⟩
  · exact .inl ⟨k,hk.trans_le hw.1,ht⟩
  · exact .inr ⟨k,hk.trans_le hw.2,ht⟩

theorem Plan.prefix_disjoint (h : Plan X Y c D) (eq : D = L ++ d :: F)
    {i j : Fin n} (hu : d.used i j) : ¬covered L i j := by
  rintro ⟨e,he,hg⟩
  have hp := h.disjoint
  rw [eq,List.pairwise_append] at hp
  exact hp.2.2 e he d (by simp) i j hg hu

theorem Plan.prefix_bits (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) (i j : Fin n) :
    d.grid (state X L) w i j =
      if covered L i j ∨ d.chosen w i j then !(X i j) else X i j := by
  unfold Arc.grid
  rw [(h.active eq).1.toggle w hw]
  by_cases hu : d.chosen w i j
  · have hn := h.prefix_disjoint eq (Arc.chosen_used hw hu)
    unfold Arc.chosen at hu
    simp [state,hn,Arc.chosen,hu]
  · unfold Arc.chosen at hu
    simp [state,Arc.chosen,hu]

theorem Plan.prefix_compatible (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) :
    Compatible X Y (d.grid (state X L) w) := by
  intro i j hij
  rw [h.prefix_bits eq hw]
  have hn : ¬(covered L i j ∨ d.chosen w i j) := by
    rintro (⟨e,he,hg⟩|hg)
    · exact (h.valid e (by simp [eq,he])).diff i j hg hij
    · exact (h.valid d (by simp [eq])).diff i j (Arc.chosen_used hw hg) hij
  simp only [ite_eq_right hn]

theorem Plan.unique_arc (h : Plan X Y c D) (hd : d ∈ D) (he : e ∈ D)
    {i j : Fin n} (hu : d.used i j) (hv : e.used i j) : d = e := by
  have hp := h.disjoint
  clear h
  induction D with
  | nil => contradiction
  | cons a D ih =>
    obtain ⟨sep,pair⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hd with rfl|hd'
    · rcases List.mem_cons.mp he with rfl|he'
      · rfl
      · exact (sep e he' _ _ hu hv).elim
    · rcases List.mem_cons.mp he with rfl|he'
      · exact (sep d hd' _ _ hv hu).elim
      · exact ih hd' he' pair

/-- On any inactive circuit the entire colour class is preserved or reversed. -/
theorem Plan.inactive_bit (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) (he : e ∈ D) (hne : e ≠ d)
    {i j : Fin n} (hu : e.used i j) :
    d.grid (state X L) w i j = if e ∈ L then !(X i j) else X i j := by
  rw [h.prefix_bits eq hw]
  have hc : covered L i j ↔ e ∈ L := by
    constructor
    · rintro ⟨f,hf,hg⟩
      rwa [h.unique_arc he (show f ∈ D by simp [eq,hf]) hu hg]
    · exact fun hm => ⟨e,hm,hu⟩
  have hn : ¬d.chosen w i j :=
    fun hg => hne (h.unique_arc he (by simp [eq]) hu (Arc.chosen_used hw hg))
  simp [hc,hn]

private theorem sameStep {S : ℕ → Step n} {p k m : ℕ} {i j : Fin n}
    (sep : ∀ k < p, ∀ l < k, Apart (S k) (S l))
    (hk : k < p) (hm : m ≤ p) (ht : (S k).touches i j) :
    Uses S m i j ↔ k < m := by
  refine ⟨?_,fun h => ⟨k,h,ht⟩⟩
  rintro ⟨l,hl,hu⟩
  rcases lt_trichotomy l k with h|rfl|h
  · exact (sep k hk l h _ _ ht hu).elim
  · exact hl
  · exact (sep l (hl.trans_le hm) k h _ _ hu ht).elim

theorem Plan.bitS (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) {k : ℕ} (hk : k < d.p)
    {i j : Fin n} (ht : (d.S k).touches i j) :
    d.grid (state X L) w i j = if k < w.1 then !(X i j) else X i j := by
  have hv := (h.valid d (by simp [eq])).steps
  have hn : ¬Uses d.T w.2 i j := by
    rintro ⟨l,hl,hu⟩
    exact hv.disjFB k hk l (hl.trans_le hw.2) _ _ ht hu
  have hu : d.used i j := .inl ⟨k,hk,ht⟩
  rw [h.prefix_bits eq hw]
  simp [h.prefix_disjoint eq hu,Arc.chosen,hn,sameStep hv.disjF hk hw.1 ht]

theorem Plan.bitT (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) {k : ℕ} (hk : k < d.q)
    {i j : Fin n} (ht : (d.T k).touches i j) :
    d.grid (state X L) w i j = if k < w.2 then !(X i j) else X i j := by
  have hv := (h.valid d (by simp [eq])).steps
  have hn : ¬Uses d.S w.1 i j := by
    rintro ⟨l,hl,hu⟩
    exact hv.disjFB l (hl.trans_le hw.1) k hk _ _ hu ht
  have hu : d.used i j := .inr ⟨k,hk,ht⟩
  rw [h.prefix_bits eq hw]
  simp [h.prefix_disjoint eq hu,Arc.chosen,hn,sameStep hv.disjB hk hw.2 ht]

end Q8.Assemble
