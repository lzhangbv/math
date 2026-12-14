import DirectedKTV.VCCube
import DirectedKTV.ULiftSkip

/-! Section 2 for the undirected model. A component in the original graph is
the union of a component of the oriented lift and its transposed component. -/
noncomputable section
namespace Undir.SignCube
open Q8 Q8.Repair Q8.Orbit Q8.Incidence Q8.Rev DirectedMix Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}


def linked (u : Incidence.Index d d) (x y : Cell n) :=
  ∀ A : Cell n → Prop, (∀ z, A z → A (rm u z)) → (∀ z, A z → A (cm u z)) →
    (∀ z, A z → A z.swap) → A x → A y

theorem links (u : Incidence.Index d d) {x y : Cell n} (h : Reach u x y) :
    linked u x y := fun A hr hc _ => h A hr hc

theorem link_iff {t : Lift.Index d} {x y : Cell n} :
    linked (Lift.full t) x y ↔ Reach (Lift.full t) x y ∨ Reach (Lift.full t) x.swap y := by
  constructor
  · intro h
    exact h (fun z => Reach (Lift.full t) x z ∨ Reach (Lift.full t) x.swap z)
      (fun z hz => hz.imp (·.trans (Reach.row _ _)) (·.trans (Reach.row _ _)))
      (fun z hz => hz.imp (·.trans (Reach.col _ _)) (·.trans (Reach.col _ _)))
      (fun z hz => hz.symm.imp (fun h => by simpa using Lift.swap_reach h) Lift.swap_reach)
      (.inl (Reach.refl _ _))
  rintro (h|h)
  · exact links _ h
  exact fun A hr hc hs h0 => h A hr hc (hs x h0)

private def pick (P : Cell n → Prop) (hp : ∃ x, P x) : Cell n := Classical.choose hp
private def rep (t : Incidence.Index d d) (x : Cell n) :=
  pick (linked t x) ⟨x,links t (Reach.refl _ _)⟩
theorem rep_mem (t : Incidence.Index d d) (x : Cell n) : linked t x (rep t x) :=
  Classical.choose_spec (show ∃ y, linked t x y from ⟨x,links t (Reach.refl _ _)⟩)

private theorem rep_eq {t : Incidence.Index d d} {x y : Cell n}
    (h : linked t x y) (g : linked t y x) : rep t x = rep t y := by
  have e : linked t x = linked t y := by
    ext z
    exact ⟨fun m A hr hc hs a => m A hr hc hs (g A hr hc hs a),
      fun m A hr hc hs a => m A hr hc hs (h A hr hc hs a)⟩
  unfold rep;congr 1

def circuit : Labelling d d (n^2) where
  key t x := Mask.cellId n (rep t x)
  same t s hs := by
    funext x
    have e : linked t x = linked s x := by unfold linked rm cm;rw [hs]
    unfold rep;apply congrArg;congr 1
  stable t _ _ h := congrArg _ (rep_eq (links t h) (links t h.symm))

theorem key_iff {t : Lift.Index d} {x y : Cell n} :
    circuit.key (Lift.full t) x = circuit.key (Lift.full t) y ↔
      Reach (Lift.full t) x y ∨ Reach (Lift.full t) x.swap y := by
  have symm {x y : Cell n} (h : linked (Lift.full t) x y) : linked (Lift.full t) y x := by
    rcases link_iff.mp h with h|h
    · exact link_iff.mpr (.inl h.symm)
    exact link_iff.mpr (.inr (by simpa using Lift.swap_reach h.symm))
  rw [←link_iff]
  constructor
  · intro h
    have e : rep (Lift.full t) x = rep (Lift.full t) y := (Mask.cellId n).injective h
    have hx := rep_mem (Lift.full t) x
    rw [e] at hx
    exact fun A hr hc hs a => symm (rep_mem _ _) A hr hc hs (hx A hr hc hs a)
  intro h; exact congrArg (Mask.cellId n) (rep_eq h (symm h))

variable (p : Signs (n^2)) (t : Lift.Index d)

theorem symm (i j : Fin n) :
    circuit.flag p (Lift.full t) i j = circuit.flag p (Lift.full t) j i :=
  congrArg p (key_iff.mpr (.inr (Reach.refl _ _)))

def ends (p : Signs (n^2)) (t : Lift.Index d) : Cover.Ends d := by
  let s := circuit.repaint p (Lift.full t)
  refine (⟨s.fst.1.val,⟨s.fst.1.property.diag,?_⟩,s.fst.1.property.cols⟩,
    ⟨s.fst.2.val,⟨s.fst.2.property.diag,?_⟩,s.fst.2.property.cols⟩)
  · intro i j
    change (if circuit.flag p (Lift.full t) i j then t.fst.2.val i j else t.fst.1.val i j) =
      (if circuit.flag p (Lift.full t) j i then t.fst.2.val j i else t.fst.1.val j i)
    rw [symm,t.fst.1.property.sym i j,t.fst.2.property.sym i j]
  intro i j
  change (if circuit.flag p (Lift.full t) i j then t.fst.1.val i j else t.fst.2.val i j) =
    (if circuit.flag p (Lift.full t) j i then t.fst.1.val j i else t.fst.2.val j i)
  rw [symm,t.fst.1.property.sym i j,t.fst.2.property.sym i j]

def repaint (p : Signs (n^2)) (t : Lift.Index d) : Lift.Index d := ⟨ends p t,fun i => (circuit.repaint p (Lift.full t)).snd (.inl i)⟩

theorem full_repaint : Lift.full (repaint p t) = circuit.repaint p (Lift.full t) := by
  refine index_inj ?_ ?_
  · rfl
  rw [Labelling.mates]
  have row (i j : Fin n) : atCell (Lift.full (repaint p t)) (.inl i) j =
      atCell (Lift.full t) (.inl i) j :=
    congrFun (congrFun (circuit.mates p (Lift.full t)) (.inl i)) j
  funext v j
  cases v with
  | inl i => exact row i j
  | inr i => rw [←Lift.coherent,←Lift.coherent,row]

theorem same_weight : Lift.wt (repaint p t) = Lift.wt t := by
  have h : H (Cover.liftEnds (repaint p t).fst) = H (Cover.liftEnds t.fst) :=
    circuit.sameH p (Lift.full t)
  unfold Lift.wt Lift.den Cover.Stars
  rw [h]

theorem invol : Function.Involutive (repaint (d:=d) p) := by
  intro u
  apply Lift.full_injective
  rw [full_repaint,full_repaint,Labelling.inv]

theorem twice (q : Signs (n^2)) :
    repaint q (repaint p t) = repaint (fun i => xor (p i) (q i)) t := by
  apply Lift.full_injective
  rw [full_repaint,full_repaint,full_repaint,Labelling.twice]

def activeKeys (t : Lift.Index d) : Finset (Fin (n^2)) :=
  (univ.filter fun x : Cell n => H (Lift.full t).fst x.1 x.2 = true).image (circuit.key (Lift.full t))

def flip (t : Lift.Index d) (i : Fin (n^2)) := (repaint (oneSign i) t).fst.1

theorem flip_cell (i : Fin (n^2)) (x : Cell n) :
    (SignCube.flip t i).val x.1 x.2 =
    if circuit.key (Lift.full t) x = i then t.fst.2.val x.1 x.2 else t.fst.1.val x.1 x.2 := by
  change circuit.left (oneSign i) (Lift.full t) x.1 x.2 = _
  simp only [Labelling.left,Labelling.flag,oneSign,Prod.mk.eta,decide_eq_true_eq];rfl

theorem no_flip {t : Lift.Index d} {i : Fin (n^2)} (h : i ∉ activeKeys t) : SignCube.flip t i = t.fst.1 := by
  apply Subtype.ext
  funext u v
  rw [flip_cell t i (u,v)]
  split
  · rename_i hx
    by_contra ne
    exact h (mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,
      (Partition.diff_iff (Lift.full t) u v).mpr (Ne.symm ne)⟩,hx⟩)
  rfl

open Q8.Partition Q8.Assemble

theorem active_is_circuit {t : Lift.Index d} {D : List (Arc n)}
    (o : Ordered (Lift.full t) D) {i : Fin (n^2)} (hi : i ∈ activeKeys t) :
    ∃ a ∈ D, (SignCube.flip t i).val = Sym t.fst.1.val (state t.fst.1.val [a]) ∧
      ∀ y : Cell n, (a.used y.1 y.2 ∨ a.used y.2 y.1) ↔ circuit.key (Lift.full t) y = i := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨a,ha,h⟩ := o.plan.cover _ _ ((diff_iff _ _ _).mp (mem_filter.mp hx).2)
  have key (y : Cell n) : (a.used y.1 y.2 ∨ a.used y.2 y.1) ↔
      circuit.key (Lift.full t) y = circuit.key (Lift.full t) x := by
    rw [eq_comm,key_iff]
    exact or_congr (o.component a ha x h y) ((o.component a ha x h y.swap).trans
      ⟨fun g => by simpa using Lift.swap_reach g, fun g => by simpa using Lift.swap_reach g⟩)
  refine ⟨a,ha,?_,key⟩
  have dif (u v : Fin n) (hu : a.used u v) : t.fst.1.val u v ≠ t.fst.2.val u v :=
    (o.plan.valid a ha).diff u v hu
  funext u v
  rw [flip_cell t _ (u,v)]
  simp only [←key]
  simp only [Sym,state,covered,List.mem_singleton,exists_eq_left,t.fst.1.property.sym v u]
  by_cases h₁ : a.used u v
  · have g := dif u v h₁
    simp only [h₁,true_or,ite_true]
    revert g;cases t.fst.1.val u v <;> cases t.fst.2.val u v <;> simp
  by_cases h₂ : a.used v u
  · have g := dif v u h₂
    rw [t.fst.1.property.sym v u,t.fst.2.property.sym v u] at g
    simp only [h₁,h₂,or_true,ite_true,ite_false]
    revert g;cases t.fst.1.val u v <;> cases t.fst.2.val u v <;> simp
  simp [h₁,h₂]

theorem cube (f : State d → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ ∑ t : Lift.Index d,
      Lift.wt t * ∑ i ∈ activeKeys t, diff f t.fst.1 (SignCube.flip t i) := by
  have h := weighted_cube (k:=n^2) (Lift.wt (d:=d)) Lift.wt_nn
    repaint invol same_weight (fun t => f t.fst.1)
    (fun p t => by rw [twice]; simp; rfl)
    (fun p t i => by rw [twice]; congr 4; funext j; by_cases e : j=i <;> simp [Cube.toggle,oneSign,e])
  rw [←Lift.demand f]
  apply le_trans h
  apply le_of_eq
  apply sum_congr rfl
  intro t _
  congr 1
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  simp [no_flip hi,diff]
end Undir.SignCube
