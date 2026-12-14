import DirectedKTV.Prefix
import DirectedKTV.OrbitBase

/-!
# Two column-incidence flips suffice

Mark just the originally red cell of each monochromatic column pair.
Every inactive circuit is entirely flipped or entirely unchanged, so its
pairs never contribute. On the active circuit, one candidate red cell at
each boundary of the two prefixes suffices, including when either prefix
is empty or full. Row incidences are left untouched.
-/

namespace Q8.Flips
open Grid Bridge Intervals Repair Assemble Incidence Orbit Classical

variable {n : ℕ} {r c : Margin n} {t : Index r c} {X Y Z : Table n}
variable {d e : Arc n} {D L F : List (Arc n)} {w : Corner} {x : Cell n}

private def val (Z : Table n) (x : Cell n) := Z x.1 x.2

/-- Originally red cells of a circuit. -/
private def Source (e : Arc n) (x : Cell n) : Prop :=
  (∃ k < e.p, x = (e.u k,e.a k)) ∨ (∃ k < e.q, x = (e.v k,e.b (k+1)))

private theorem source (h : Plan t.fst.1.val t.fst.2.val c D)
    (hx : val (H t.fst) x = true) (hr : val t.fst.1.val x = true) :
    ∃ e ∈ D, Source e x := by
  have hd : t.fst.1.val x.1 x.2 ≠ t.fst.2.val x.1 x.2 := by
    intro heq
    simp [val,H,delta,heq] at hx
  obtain ⟨e,he,hu⟩ := h.cover _ _ hd
  refine ⟨e,he,?_⟩
  have hv := (h.valid _ he).steps
  rcases hu with ⟨k,hk,hi,hj⟩ | ⟨k,hk,hi,hj⟩
  · rcases hj with hj|hj
    · exact .inl ⟨k,hk,Prod.ext hi hj⟩
    · unfold val at hr
      rw [hi,hj,(hv.forward k hk).new] at hr
      contradiction
  · rcases hj with hj|hj
    · exact .inr ⟨k,hk,Prod.ext hi hj⟩
    · unfold val at hr
      rw [hi,hj,(hv.backward k hk).new] at hr
      contradiction

/-- Observed raw bits as a function of the cut positions on this circuit. -/
private structure Bits (Z : Table n) (e : Arc n) (w : Corner) : Prop where
  s : ∀ k < e.p, Z (e.u k) (e.a k) = (if k < w.1 then false else true) ∧
    Z (e.u k) (e.a (k+1)) = (if k < w.1 then true else false)
  t : ∀ k < e.q, Z (e.v k) (e.b (k+1)) = (if k < w.2 then false else true) ∧
    Z (e.v k) (e.b k) = (if k < w.2 then true else false)

private theorem observe (h : Plan X Y c D) (eq : D = L ++ d :: F)
    (hw : Inside d.p d.q w) (he : e ∈ D) :
    ∃ z, Inside e.p e.q z ∧ Bits (d.grid (state X L) w) e z ∧
      (0 < z.1+z.2 → z.1+z.2 < e.p+e.q → e = d ∧ z = w) := by
  have hv := (h.valid e he).steps
  by_cases same : e = d
  · subst e
    refine ⟨w,hw,⟨?_,?_⟩,fun _ _ => ⟨rfl,rfl⟩⟩
    · intro k hk
      have hx := h.bitS eq hw hk (i:=d.u k) (j:=d.a k) ⟨rfl,.inl rfl⟩
      have hy := h.bitS eq hw hk (i:=d.u k) (j:=d.a (k+1)) ⟨rfl,.inr rfl⟩
      have h0 : X (d.u k) (d.a k) = true := (hv.forward k hk).old
      have h1 : X (d.u k) (d.a (k+1)) = false := (hv.forward k hk).new
      simp only [hx,hy,h0,h1,Bool.not_true,Bool.not_false,and_self]
    · intro k hk
      have hx := h.bitT eq hw hk (i:=d.v k) (j:=d.b (k+1)) ⟨rfl,.inl rfl⟩
      have hy := h.bitT eq hw hk (i:=d.v k) (j:=d.b k) ⟨rfl,.inr rfl⟩
      have h0 : X (d.v k) (d.b (k+1)) = true := (hv.backward k hk).old
      have h1 : X (d.v k) (d.b k) = false := (hv.backward k hk).new
      simp only [hx,hy,h0,h1,Bool.not_true,Bool.not_false,and_self]
  let z : Corner := if e ∈ L then (e.p,e.q) else (0,0)
  refine ⟨z,?_,⟨?_,?_⟩,?_⟩
  · by_cases hm : e ∈ L <;> simp [Inside,z,hm]
  · intro k hk
    have hx := h.inactive_bit eq hw he same (i:=e.u k) (j:=e.a k) (.inl ⟨k,hk,rfl,.inl rfl⟩)
    have hy := h.inactive_bit eq hw he same (i:=e.u k) (j:=e.a (k+1)) (.inl ⟨k,hk,rfl,.inr rfl⟩)
    have h0 : X (e.u k) (e.a k) = true := (hv.forward k hk).old
    have h1 : X (e.u k) (e.a (k+1)) = false := (hv.forward k hk).new
    rw [hx,hy,h0,h1]
    by_cases hm : e ∈ L <;> simp [z,hm,hk]
  · intro k hk
    have hx := h.inactive_bit eq hw he same (i:=e.v k) (j:=e.b (k+1)) (.inr ⟨k,hk,rfl,.inl rfl⟩)
    have hy := h.inactive_bit eq hw he same (i:=e.v k) (j:=e.b k) (.inr ⟨k,hk,rfl,.inr rfl⟩)
    have h0 : X (e.v k) (e.b (k+1)) = true := (hv.backward k hk).old
    have h1 : X (e.v k) (e.b k) = false := (hv.backward k hk).new
    rw [hx,hy,h0,h1]
    by_cases hm : e ∈ L <;> simp [z,hm,hk]
  · by_cases hm : e ∈ L <;> simp [z,hm]

private theorem row_good (link : Linked t e) (bits : Bits Z e w) (hr : Source e x) :
    val Z (rm t x) ≠ val Z x := by
  rcases hr with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · obtain ⟨hx,hy⟩ := bits.s k hk
    rw [link.rowS k hk]
    simp [val,hx,hy]
  · obtain ⟨hx,hy⟩ := bits.t k hk
    rw [link.rowT k hk]
    simp [val,hx,hy]

private def c₁ (e : Arc n) (w : Corner) : Cell n :=
  if w.1 < e.p then (e.u w.1,e.a w.1) else (e.v (e.q-1),e.b e.q)

private def c₂ (e : Arc n) (w : Corner) : Cell n :=
  if w.2 = 0 then (e.u 0,e.a 0) else (e.v (w.2-1),e.b w.2)

/-- A monochromatic pair forces a nontrivial prefix and one of the two
candidate red cells. There is no restriction on repeated column labels. -/
private theorem bad_col (hv : ValidArc X Y c e) (link : Linked t e)
    (hw : Inside e.p e.q w) (bits : Bits Z e w) (hr : Source e x)
    (bad : val Z (cm t x) = val Z x) :
    0 < w.1+w.2 ∧ w.1+w.2 < e.p+e.q ∧ (x = c₁ e w ∨ x = c₂ e w) := by
  have hp := hv.hp
  have hq := hv.hq
  have hi := hw.1
  have hj := hw.2
  rcases hr with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
  · cases k with
    | zero =>
      rw [link.start] at bad
      simp only [val,(bits.t 0 hq).2,(bits.s 0 hp).1] at bad
      split at bad <;> split at bad <;> try contradiction
      · refine ⟨by omega,by omega,.inl ?_⟩
        simp [c₁,show w.1 = 0 by omega,hp]
      · refine ⟨by omega,by omega,.inr ?_⟩
        simp [c₂,show w.2 = 0 by omega]
    | succ k =>
      have eq := congrArg (cm t) (link.colS k hk)
      rw [cm_inv] at eq
      rw [← eq] at bad
      simp only [val,(bits.s k (by omega)).2,(bits.s (k+1) hk).1] at bad
      have he : w.1 = k+1 := by split at bad <;> split at bad <;> first | contradiction | omega
      refine ⟨by omega,by omega,.inl ?_⟩
      simp [c₁,he,hk]
  · by_cases hn : k+1 < e.q
    · rw [link.colT k hn] at bad
      simp only [val,(bits.t (k+1) hn).2,(bits.t k hk).1] at bad
      have he : w.2 = k+1 := by split at bad <;> split at bad <;> first | contradiction | omega
      refine ⟨by omega,by omega,.inr ?_⟩
      simp [c₂,he]
    · have he : k+1 = e.q := by omega
      have eq := congrArg (cm t) link.stop
      rw [cm_inv,show e.q-1 = k by omega,← he] at eq
      rw [← eq] at bad
      have ht := (bits.s (e.p-1) (by omega)).2
      rw [show e.p-1+1 = e.p by omega] at ht
      simp only [val,ht,(bits.t k hk).1] at bad
      split at bad <;> split at bad <;> try contradiction
      · refine ⟨by omega,by omega,.inl ?_⟩
        simp [c₁,show ¬w.1 < e.p by omega,← he]
      · refine ⟨by omega,by omega,.inr ?_⟩
        simp [c₂,show w.2 = k+1 by omega]

/-- A list of cell IDs affects only column incidences. -/
def flipBit (s : Finset (Cell n)) : V n → Fin n → Bool
  | .inl _, _ => false
  | .inr j, i => decide ((i,j) ∈ s)

def corrected (Z : Table n) (s : Finset (Cell n)) (v : V n) (i : Fin n) :=
  xor (bit Z v i) (flipBit s v i)

private theorem toggle_one {a b x y f g : Bool} (opp : b ≠ a)
    (hf : f = true ↔ a = true ∧ y = x) (hg : g = true ↔ b = true ∧ x = y) :
    xor y g ≠ xor x f := by
  revert opp hf hg
  cases a <;> cases b <;> cases x <;> cases y <;> cases f <;> cases g <;> decide

theorem flips (t : Index r c) (h : Plan t.fst.1.val t.fst.2.val c D)
    (link : ∀ d ∈ D, Linked t d) (eq : D = L ++ d :: F) (hw : Inside d.p d.q w) :
    ∃ s : Finset (Cell n), s.card ≤ 2 ∧
      ∀ v i, bit (H t.fst) v i = true →
        corrected (d.grid (state t.fst.1.val L) w) s v (atCell t v i) ≠
        corrected (d.grid (state t.fst.1.val L) w) s v i := by
  let Z := d.grid (state t.fst.1.val L) w
  let red := val t.fst.1.val
  have good (x : Cell n) (hx : val (H t.fst) x = true) (hr : red x = true) :
      val Z (rm t x) ≠ val Z x ∧
      (val Z (cm t x) = val Z x → x = c₁ d w ∨ x = c₂ d w) := by
    obtain ⟨e,he,hs⟩ := source h hx hr
    obtain ⟨z,hz,bits,active⟩ := observe h eq hw he
    refine ⟨row_good (link e he) bits hs,?_⟩
    intro bad
    obtain ⟨lo,hi,choice⟩ := bad_col (h.valid e he) (link e he) hz bits hs bad
    obtain ⟨rfl,rfl⟩ := active lo hi
    exact choice
  let candidates : Finset (Cell n) := {c₁ d w,c₂ d w}
  let s := candidates.filter (fun x => red x = true ∧ val Z (cm t x) = val Z x)
  have spec (x : Cell n) (hx : val (H t.fst) x = true) :
      decide (x ∈ s) = true ↔ red x = true ∧ val Z (cm t x) = val Z x := by
    rw [decide_eq_true_eq]
    refine ⟨fun hh => (Finset.mem_filter.mp hh).2,?_⟩
    intro pair
    have hc : x ∈ candidates := by simpa [candidates] using (good x hx pair.1).2 pair.2
    exact Finset.mem_filter.mpr ⟨hc,pair⟩
  refine ⟨s,?_,?_⟩
  · apply (Finset.card_filter_le _ _).trans
    by_cases he : c₁ d w = c₂ d w <;> simp [candidates,he]
  rintro (i|j) k hk
  · have row (x : Cell n) (hx : val (H t.fst) x = true) : val Z (rm t x) ≠ val Z x := by
      by_cases hr : red x = true
      · exact (good x hx hr).1
      have hy : val (H t.fst) (rm t x) = true := atCell_mem t (.inl x.1) x.2 hx
      have opp : red (rm t x) ≠ red x := atCell_opp t (.inl x.1) x.2 hx
      have ht : red (rm t x) = true := by
        revert hr opp
        cases red x <;> cases red (rm t x) <;> decide
      have ha := (good _ hy ht).1
      rw [rm_inv] at ha
      exact Ne.symm ha
    simp only [corrected,flipBit,Bool.xor_false]
    exact row (i,k) hk
  · let x : Cell n := (k,j)
    have hx : val (H t.fst) x = true := hk
    have hy : val (H t.fst) (cm t x) = true := atCell_mem t (.inr j) k hk
    have opp : red (cm t x) ≠ red x := atCell_opp t (.inr j) k hk
    have hs := spec (cm t x) hy
    rw [cm_inv] at hs
    exact toggle_one opp (spec x hx) hs

end Q8.Flips
