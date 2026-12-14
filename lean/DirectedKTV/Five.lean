import DirectedKTV.Symbols
/-! One more fixed bit on the backward step frees a slot in the local code. -/
noncomputable section
namespace Q8.Tight
open Sharp Repair Kernel Incidence Orbit Partition Assemble Bridge Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {t s : Index r c} {U V : State r c}
def Valid5 (a : Data n) (U V : State r c) (t : Index r c) :=
  Sharp.Valid a U V t ∧ a.Z (a.b.1 1) (a.b.2 3) = true

theorem make5 {D L F : List (Arc n)} {d : Arc n} {i j : ℕ} {w : Grid.Corner} {l m : Fin n}
    (h : Ordered t D) (eq : D = L ++ d :: F) (p : Place d i j w)
    (raw : Raw r c (d.grid (state t.fst.1.val L) w) (d.a w.1) (d.b w.2))
    (ord : c (d.a w.1) ≤ c (d.b w.2))
    (cov : localTo (frame d i j w l m) U.val V.val)
    (loc : localTo (frame d i j w l m) U.val (d.grid (state t.fst.1.val L) w)) :
    ∃ a, Valid5 a U V t := by
  let b := frame d i j w l m
  let Z := d.grid (state t.fst.1.val L) w
  refine ⟨⟨b,Z,companion t.fst.1.val t.fst.2.val Z,t.fst.1.val (root b).1 (root b).2⟩,
    ⟨cov,loc,p.entries l m h.plan eq,raw,ord,rfl,h.plan.prefix_compatible eq p.inside,
    opposite p h eq l m,rfl,d,h.component d (by simp [eq]) _ (p.used l m),p.used l m,?_⟩,?_⟩
  rotate_left
  · have st := (h.plan.valid d (by simp [eq])).steps
    have sb : t.fst.1.val (d.v j) (d.b (j+1)) = true := (st.backward j p.hj).old
    have db : t.fst.1.val (d.v j) (d.b j) = false := (st.backward j p.hj).new
    change d.grid (state t.fst.1.val L) w (d.v j) (d.b (other j w.2)) = true
    rw [h.plan.bitT eq p.inside p.hj ((p.second _ _).mp ⟨rfl,.inr rfl⟩)]
    rcases p.xy.2 with v|v <;> simp [v,other,sb,db]
  intro x hx least no
  have th := (h.threshold eq x hx least).1
  have off : ¬d.chosen w x.1 x.2 := fun g => no (Arc.chosen_used p.inside g)
  change d.grid (state t.fst.1.val L) w x.1 x.2 ≠ _ ↔ _
  rw [h.plan.prefix_bits eq p.inside,th]
  simp only [off,or_false]
  split <;> simp_all only [ne_eq,Bool.not_eq_self,not_false_eq_true,not_true_eq_false,iff_true,iff_false]

private theorem recover_one {f g : Fin n → Bool} (j : Fin n)
    (eq : (∑ l,(f l).toNat) = ∑ l,(g l).toNat)
    (off : ∀ l, l ≠ j → f l = g l) : f j = g j := by
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add _ (fun l => (g l).toNat) (mem_univ j)] at eq
  have h := sum_congr (s₁:=univ.erase j) rfl (fun l hl => congrArg Bool.toNat (off l (mem_erase.mp hl).1))
  rw [h] at eq
  have := Nat.add_left_cancel eq
  revert this; cases f j <;> cases g j <;> decide

abbrev Bits5 := Bool × Bool × Bool × Bool × Bool
def five (b : Box n) (Z : Table n) : Bits5 :=
  let u := fun i j => Z (b.1 i) (b.2 j)
  (u 0 2,u 1 0,u 2 0,u 2 1,u 2 2)

theorem restore5 {a d : Data n} (h : Valid5 a U V t) (g : Valid5 d U V s)
    (hb : a.b = d.b) (hz : five a.b a.Z = five d.b d.Z) : a.Z = d.Z := by
  apply Sharp.restore h.1 g.1 hb
  have small := g.1.small
  have hsmall := h.1.small
  have last := g.2
  rw [← hb] at hz small last ⊢
  simp only [five,Prod.mk.injEq] at hz
  have agree (j : Fin n) (hj : j ≠ a.b.2 1) :
      a.Z (a.b.1 1) j = d.Z (a.b.1 1) j := by
    by_cases m : Has a.b.2 j
    · obtain ⟨l,rfl⟩ := m
      fin_cases l
      · exact hz.2.1
      · exact (hj rfl).elim
      · exact hsmall.2.2.trans small.2.2.symm
      · exact h.2.trans last.symm
    have inD := g.1.inside
    rw [← hb] at inD
    exact (not_ne_iff.mp fun u => m (h.1.inside _ _ u).2).symm.trans
      (not_ne_iff.mp fun u => m (inD _ _ u).2)
  have eq := recover_one _ ((h.1.raw.rows (a.b.1 1)).trans (g.1.raw.rows _).symm) agree
  simp only [six,Prod.mk.injEq]
  exact ⟨hz.1,hz.2.1,eq,hz.2.2⟩
end Q8.Tight
