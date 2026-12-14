import DirectedKTV.Pane
namespace Q8.Sharp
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


variable {i j : ℕ}
private theorem arc_colour (h : Place d i j w) (p : Plan X Y c D)
    (eq : D = L ++ d :: F) (l m : Fin n) :
    let C := stain (frame d i j w l m) (d.grid (state X L) w)
    (∀ k < d.p, C (d.u k) (d.a k) = decide (i < k) ∧
      C (d.u k) (d.a (k+1)) = decide (k < i)) ∧
    (∀ k < d.q, C (d.v k) (d.b (k+1)) = decide (j ≤ k) ∧
      C (d.v k) (d.b k) = decide (k ≤ j)) := by
  have st := (p.valid d (by simp [eq])).steps
  dsimp only
  constructor
  · intro k hk
    have f := st.forward k hk
    have sf : X (d.u k) (d.a k) = true := f.old
    have df : X (d.u k) (d.a (k+1)) = false := f.new
    have a : (d.S k).touches (d.u k) (d.a k) := ⟨rfl,.inl rfl⟩
    have b : (d.S k).touches (d.u k) (d.a (k+1)) := ⟨rfl,.inr rfl⟩
    rw [h.stain_eq,h.stain_eq]
    by_cases e : k = i
    · subst k
      simp [a,b]
    have dis : Apart (d.S k) (d.S i) := by
      rcases lt_or_gt_of_ne e with lt|gt
      · exact (st.disjF i h.hi k lt).symm
      · exact st.disjF k hk i gt
    have opp := st.disjFB k hk j h.hj
    rw [ite_eq_right (dis _ _ a),ite_eq_right (dis _ _ b),ite_eq_right (opp _ _ a),ite_eq_right (opp _ _ b),
        p.bitS eq h.inside hk a,p.bitS eq h.inside hk b,sf,df]
    have := h.xy.1
    by_cases lt : k < i
    · simp [lt,show ¬i < k by omega,show k < w.1 by omega]
    simp [lt,show i < k by omega,show ¬k < w.1 by omega]
  · intro k hk
    have f := st.backward k hk
    have sf : X (d.v k) (d.b (k+1)) = true := f.old
    have df : X (d.v k) (d.b k) = false := f.new
    have a : (d.T k).touches (d.v k) (d.b (k+1)) := ⟨rfl,.inl rfl⟩
    have b : (d.T k).touches (d.v k) (d.b k) := ⟨rfl,.inr rfl⟩
    have opp := (st.disjFB i h.hi k hk).symm
    rw [h.stain_eq,h.stain_eq,ite_eq_right (opp _ _ a),ite_eq_right (opp _ _ b)]
    by_cases e : k = j
    · subst k
      simp [a,b]
    have dis : Apart (d.T k) (d.T j) := by
      rcases lt_or_gt_of_ne e with lt|gt
      · exact (st.disjB j h.hj k lt).symm
      · exact st.disjB k hk j gt
    rw [ite_eq_right (dis _ _ a),ite_eq_right (dis _ _ b),p.bitT eq h.inside hk a,p.bitT eq h.inside hk b,sf,df]
    have := h.xy.2
    by_cases lt : k < j
    · simp [show ¬j ≤ k by omega,show k ≤ j by omega,show k < w.2 by omega]
    simp [show j ≤ k by omega,show ¬k ≤ j by omega,show ¬k < w.2 by omega]

private theorem active_opp (h : Place d i j w) (p : Plan X Y c D)
    (eq : D = L ++ d :: F) (l m : Fin n) (link : Linked t d) (src : Source d x) :
    let C := stain (frame d i j w l m) (d.grid (state X L) w)
    val C (cm t x) ≠ val C x := by
  obtain ⟨f,b⟩ := arc_colour h p eq l m
  have hp := h.hi
  have hq := h.hj
  rcases src with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
  · cases k with
    | zero =>
      rw [link.start]
      simp [val,(f 0 hk).1,(b 0 (by omega)).2]
    | succ k =>
      have a := congrArg (cm t) (link.colS k hk)
      rw [cm_inv] at a
      rw [← a]
      simp only [val,(f k (by omega)).2,(f (k+1) hk).1]
      grind
  · by_cases hn : k+1 < d.q
    · rw [link.colT k hn]
      simp only [val,(b k hk).1,(b (k+1) hn).2]
      grind
    have he : k+1 = d.q := by omega
    have a := congrArg (cm t) link.stop
    rw [cm_inv,show d.q-1 = k by omega,← he] at a
    rw [← a]
    have fs := (f (d.p-1) (by omega)).2
    rw [show d.p-1+1 = d.p by omega] at fs
    simp only [val,fs,(b k hk).1]
    grind

theorem opposite (h : Place d i j w) (o : Partition.Ordered t D)
    (eq : D = L ++ d :: F) (l m : Fin n) :
    let Z := d.grid (state t.fst.1.val L) w
    let b := frame d i j w l m
    ∀ v a, bit (H t.fst) v a = true → tint b Z v (atCell t v a) ≠ tint b Z v a := by
  intro Z b
  let C := stain b Z
  have good (x : Cell n) (hx : val (H t.fst) x = true) (hr : val t.fst.1.val x = true) :
      val Z (rm t x) ≠ val Z x ∧ val C (cm t x) ≠ val C x := by
    obtain ⟨e,he,hs⟩ := source o.plan hx hr
    obtain ⟨z,_,bits,_⟩ := observe o.plan eq h.inside he
    refine ⟨row_good (o.linked e he) bits hs,?_⟩
    by_cases same : e = d
    · subst e
      exact active_opp h o.plan eq l m (o.linked d he) hs
    have off (y : Cell n) (hu : e.used y.1 y.2) :
        val C y = if e ∈ L then !(val t.fst.1.val y) else val t.fst.1.val y := by
      have no : ¬d.used y.1 y.2 := fun hd => same (o.plan.unique_arc he (by simp [eq]) hu hd)
      have nf : ¬(d.S i).touches y.1 y.2 := fun g => no (.inl ⟨i,h.hi,g⟩)
      have nb : ¬(d.T j).touches y.1 y.2 := fun g => no (.inr ⟨j,h.hj,g⟩)
      unfold val C b Z
      rw [h.stain_eq,ite_eq_right nf,ite_eq_right nb,o.plan.inactive_bit eq h.inside he same hu]
    have hu : e.used x.1 x.2 := by
      rcases hs with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩
      · exact .inl ⟨k,hk,rfl,.inl rfl⟩
      exact .inr ⟨k,hk,rfl,.inl rfl⟩
    rw [off _ (o.closed he x hu).2,off _ hu]
    have ne : val t.fst.1.val (cm t x) ≠ val t.fst.1.val x := atCell_opp t (.inr x.2) x.1 hx
    split <;> simp [ne]
  intro v a ha
  have fo : bit t.fst.1.val v (atCell t v a) ≠ bit t.fst.1.val v a := atCell_opp t v a ha
  have direct (v : V n) (k : Fin n) (hk : bit (H t.fst) v k = true)
      (red : bit t.fst.1.val v k = true) : tint b Z v (atCell t v k) ≠ tint b Z v k := by
    cases v with
    | inl u => exact (good (u,k) hk red).1
    | inr u => exact (good (k,u) hk red).2
  by_cases red : bit t.fst.1.val v a = true
  · exact direct v a ha red
  have rev := direct v _ (atCell_mem t v a ha) (by grind)
  rw [atCell_inv] at rev
  exact rev.symm
end Q8.Sharp
