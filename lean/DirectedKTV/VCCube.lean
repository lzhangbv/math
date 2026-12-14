import DirectedKTV.VCRecolour

/-! Section 2 (Lemma 2.2). A coordinate is the representative of an orbit
of the uncoloured incidence pairing. Only representatives of actual
difference circuits are retained in the final sum. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Sharp Finset DirectedMix DirectedMix.Pairing Partition Assemble
open scoped Classical
variable {n : ℕ} {r c : Margin n}

private def select (B : Cell n → Prop) (hb : ∃ x, B x) : Cell n := Classical.choose hb

private def rep (t : Index r c) (x : Cell n) :=
  select (Reach t x) ⟨x,Reach.refl _ _⟩

theorem rep_mem (t : Index r c) (x : Cell n) : Reach t x (rep t x) :=
  Classical.choose_spec (show ∃ y, Reach t x y from ⟨x,Reach.refl _ _⟩)

theorem rep_const {t : Index r c} {x y : Cell n} (h : Reach t x y) : rep t x = rep t y := by
  have e : Reach t x = Reach t y :=
    funext fun _ => propext ⟨fun s => h.symm.trans s,fun s => h.trans s⟩
  unfold rep
  congr 1

def circuit : Labelling r c (n^2) where
  key t x := Mask.cellId n (rep t x)
  same t s hs := by
    funext x
    have e : Reach t x = Reach s x := by
      unfold Reach rm cm;rw [hs]
    unfold rep
    apply congrArg
    congr 1
  stable _ _ _ h := congrArg _ (rep_const h)

theorem circuit_iff {t : Index r c} {x y : Cell n} :
    circuit.key t x = circuit.key t y ↔ Reach t x y := by
  refine ⟨?_,circuit.stable t x y⟩
  intro h
  have e : rep t x = rep t y := (Mask.cellId n).injective h
  exact (rep_mem t x).trans (by rw [e];exact (rep_mem t y).symm)

def activeKeys (t : Index r c) : Finset (Fin (n^2)) :=
  (univ.filter fun x : Cell n => H t.fst x.1 x.2 = true).image (circuit.key t)

def flip (t : Index r c) (i : Fin (n^2)) := (circuit.repaint (oneSign i) t).fst.1

theorem flip_cell (t : Index r c) (i : Fin (n^2)) (x : Cell n) :
    (flip t i).val x.1 x.2 = if circuit.key t x = i then t.fst.2.val x.1 x.2 else t.fst.1.val x.1 x.2 := by
  change circuit.left (oneSign i) t x.1 x.2 = _
  simp [Labelling.left,Labelling.flag,oneSign]

theorem no_flip {t : Index r c} {i : Fin (n^2)} (h : i ∉ activeKeys t) : flip t i = t.fst.1 := by
  apply Subtype.ext
  funext u v
  rw [flip_cell t i (u,v)]
  split
  · rename_i hx
    by_contra ne
    exact h (mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,(diff_iff t u v).mpr (Ne.symm ne)⟩,hx⟩)
  rfl

theorem flip_single {t : Index r c} {D : List (Arc n)} (o : Ordered t D)
    {d : Arc n} (hd : d ∈ D) {x : Cell n} (hx : d.used x.1 x.2) :
    (flip t (circuit.key t x)).val = state t.fst.1.val [d] := by
  funext i j
  rw [flip_cell t _ (i,j)]
  have same : circuit.key t (i,j) = circuit.key t x ↔ d.used i j :=
    eq_comm.trans (circuit_iff.trans (o.component d hd x hx (i,j)).symm)
  simp only [same,state,covered,List.mem_singleton,exists_eq_left]
  split
  · rename_i hu
    have h := (o.plan.valid d hd).diff i j hu
    revert h;cases t.fst.1.val i j <;> cases t.fst.2.val i j <;> decide
  rfl

theorem active_is_circuit {t : Index r c} {D : List (Arc n)} (o : Ordered t D)
    {i : Fin (n^2)} (hi : i ∈ activeKeys t) :
    ∃ d ∈ D, (flip t i).val = state t.fst.1.val [d] ∧
      ∀ y : Cell n, d.used y.1 y.2 ↔ circuit.key t y = i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨d,hd,h⟩ := o.plan.cover _ _ ((diff_iff _ _ _).mp (mem_filter.mp hx).2)
  exact ⟨d,hd,flip_single o hd (x:=x) h,fun y =>
    (o.component d hd x h y).trans (circuit_iff.symm.trans eq_comm)⟩

theorem cube (f : State r c → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ ∑ t : Index r c, wt t * ∑ i ∈ activeKeys t, diff f t.fst.1 (flip t i) := by
  apply (circuit.parity f).trans
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [no_flip hi,diff]

end Q8.Rev
