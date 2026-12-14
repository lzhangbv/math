import DirectedKTV.URecordBase

/-! At the least cell of a conjugate pair of orbits, the projected
prefix status is decided by the smaller orbit key. -/
noncomputable section
namespace Undir.Record
open Q8 Q8.Repair Q8.Incidence Q8.Orbit Q8.Assemble Q8.Partition Q8.Sharp Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {t : Lift.Index d}
variable {D L F : List (Arc n)} {a : Arc n} {i j : ℕ} {w : Grid.Corner}

theorem sym_compatible {X Y Z : Table n} (hX : Graph X) (hY : Graph Y)
    (h : Compatible X Y Z) : Compatible X Y (Sym X Z) := by
  intro i j hij
  have hji := (hX.sym j i).trans (hij.trans (hY.sym i j))
  unfold Sym
  rw [h i j hij,h j i hji,hX.sym j i]
  simp

private theorem earlier (h : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (p : Place a i j w) (x : Cell n) (no : ¬a.used x.1 x.2) :
    a.grid (state t.fst.1.val L) w x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔ covered L x.1 x.2 := by
  have hn : ¬a.chosen w x.1 x.2 := fun hx => no (Arc.chosen_used p.inside hx)
  change a.grid (state (Lift.full t).fst.1.val L) w x.1 x.2 ≠
    (Lift.full t).fst.1.val x.1 x.2 ↔ _
  rw [h.plan.prefix_bits eq p.inside]
  by_cases hc : covered L x.1 x.2 <;> simp [hc,hn]

private theorem sym_earlier (h : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (p : Place a i j w) (x : Cell n) (hx : H (Lift.full t).fst x.1 x.2 = true)
    (hf : First t x) (no : ¬a.used x.1 x.2) (ns : ¬a.used x.2 x.1) :
    Sym t.fst.1.val (a.grid (state t.fst.1.val L) w) x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔
      (Mask.cellId n x).val < key a := by
  have he := earlier h eq p x.swap ns
  simp only [Prod.fst_swap,Prod.snd_swap] at he
  rw [sym_ne t.fst.1.property.toGraph,earlier h eq p x no,he,
    (h.threshold eq x hx hf.1).1]
  refine ⟨Or.rec id ?_,.inl⟩
  rintro ⟨u,hu,hx'⟩
  obtain ⟨y,hy,he⟩ := (key_spec (x:=x.swap) hx').1
  have hr := (h.component u (by simp [eq,hu]) x.swap hx' y).mp hy
  have hl : (Mask.cellId n x).val ≤ (Mask.cellId n y).val := hf.2 y hr
  have hs := h.sorted
  rw [eq,List.pairwise_append,List.pairwise_cons] at hs
  rw [he] at hl
  exact hl.trans_lt (hs.2.2 u hu a (by simp))

theorem make (h : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (p : Place a i j w) (l m : Fin n)
    (vis : ∀ u v, a.used u v →
      Sym t.fst.1.val (a.grid (state t.fst.1.val L) w) u v =
        a.grid (state t.fst.1.val L) w u v) :
    let b := frame a i j w l m
    let R := Sym t.fst.1.val (a.grid (state t.fst.1.val L) w)
    Valid t b R (companion t.fst.1.val t.fst.2.val R) (t.fst.1.val (root b).1 (root b).2) := by
  intro b R
  have ag : Compatible t.fst.1.val t.fst.2.val R :=
    sym_compatible t.fst.1.property.toGraph t.fst.2.property.toGraph
      (h.plan.prefix_compatible eq p.inside)
  refine ⟨rfl,ag,colour_opp h eq p l m vis,rfl,a,?_,p.used l m,sym_earlier h eq p⟩
  exact h.component a (by simp [eq]) (root b) (p.used l m)
end Undir.Record
