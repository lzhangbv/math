import DirectedKTV.VCCube
import DirectedKTV.VRRoute

/-! The Walsh bound can be evaluated after repainting every circuit
whose least cell precedes the selected one. The change of variables
is involutive even though the set of earlier circuits depends on the
pairing. This lets the same decoder serve both comparison proofs. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Sharp Finset DirectedMix Partition Assemble
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {t : Index r c} {i : Fin (m^2)}
  {L D F : List (Arc m)} {d : Arc m}

def earlier (t : Index r c) (i : Fin (m^2)) : Signs (m^2) := fun j =>
  decide (∃ x : Cell m, circuit.key t x = j ∧
    ∀ y : Cell m, circuit.key t y = i → Mask.cellId m x < Mask.cellId m y)

def shifted (i : Fin (m^2)) (t : Index r c) := circuit.repaint (earlier t i) t

theorem shifted_keys (t : Index r c) (i : Fin (m^2)) :
    circuit.key (shifted i t) = circuit.key t := circuit.same _ _ (circuit.mates _ _)

theorem shifted_involution (i : Fin (m^2)) :
    Function.Involutive (shifted (r:=r) (c:=c) i) := by
  intro t
  have h : earlier (shifted i t) i = earlier t i := by
    unfold earlier
    simp only [shifted_keys]
  change circuit.repaint (earlier (shifted i t) i) (shifted i t) = t
  rw [h]
  exact circuit.inv _ _

theorem shifted_active (t : Index r c) (i : Fin (m^2)) :
    activeKeys (shifted i t) = activeKeys t := by
  have e : H (shifted i t).fst = H t.fst := circuit.sameH _ _
  unfold activeKeys
  rw [shifted_keys,e]

theorem shifted_cube (f : State r c → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ ∑ t : Index r c, wt t *
      ∑ i ∈ activeKeys t, diff f (shifted i t).fst.1 (flip (shifted i t) i) := by
  apply (cube f).trans
  apply le_of_eq
  have fil (t : Index r c) : activeKeys t = univ.filter (fun i => i ∈ activeKeys t) := by
    ext; simp
  conv_lhs =>
    arg 2; ext t; rw [fil t,sum_filter,mul_sum]
  conv_rhs =>
    arg 2; ext t; rw [fil t,sum_filter,mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun (t : Index r c) i =>
    wt t * (if i ∈ activeKeys t then diff f (shifted i t).fst.1 (flip (shifted i t) i) else 0))]
  apply sum_congr rfl
  intro i _
  let e := Function.Involutive.toPerm _ (shifted_involution (r:=r) (c:=c) i)
  rw [←Equiv.sum_comp e (fun t : Index r c =>
    wt t * (if i ∈ activeKeys t then diff f t.fst.1 (flip t i) else 0))]
  apply sum_congr rfl
  intro t _
  have w : wt (shifted i t) = wt t := circuit.same_weight _ _
  change wt (shifted i t) * (if i ∈ activeKeys (shifted i t) then _ else _) = _
  rw [w,shifted_active]
  rfl

def labels (t : Index r c) (i : Fin (m^2)) (d : Arc m) :=
  ∀ x : Cell m, d.used x.1 x.2 ↔ circuit.key t x = i

theorem labels_mem (h : labels t i d) (hi : i ∈ activeKeys t) :
    ∃ x : Cell m, d.used x.1 x.2 := by
  obtain ⟨x,_,hx⟩ := mem_image.mp hi
  exact ⟨x,(h x).mpr hx⟩

theorem earlier_spec (o : Ordered t D) (eq : D=L++d::F)
    (hi : i ∈ activeKeys t) (hd : labels t i d)
    (x : Cell m) (hx : H t.fst x.1 x.2 = true) :
    earlier t i (circuit.key t x) = true ↔ covered L x.1 x.2 := by
  obtain ⟨e,he,hu⟩ := o.plan.cover _ _ ((diff_iff _ _ _).mp hx)
  obtain ⟨z,hz⟩ := labels_mem hd hi
  obtain ⟨⟨w,hw,hk⟩,_⟩ := key_spec (x:=z) hz
  have both (z : Cell m) : circuit.key t z = circuit.key t x ↔ e.used z.1 z.2 :=
    eq_comm.trans (circuit_iff.trans (o.component e he x hu z).symm)
  have sorted := o.sorted
  rw [eq,List.pairwise_append,List.pairwise_cons] at sorted
  have lower : key e < key d ↔ covered L x.1 x.2 := by
    constructor
    · intro lt
      rcases List.mem_append.mp (eq ▸ he : e ∈ L++d::F) with l | p
      · exact ⟨e,l,hu⟩
      rcases List.mem_cons.mp p with rfl|p
      · exact (lt_irrefl _ lt).elim
      exact (lt_asymm lt (sorted.2.1.1 _ p)).elim
    · rintro ⟨b,hb,hbu⟩
      have eb := o.plan.unique_arc he (show b ∈ D by simp [eq,hb]) hu hbu
      exact sorted.2.2 _ (eb.symm ▸ hb) _ List.mem_cons_self
  rw [← lower, earlier,decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,lt⟩
    exact ((key_spec (x:=z) ((both z).mp hz)).2.trans_lt
      (show (Mask.cellId m z).val < (Mask.cellId m w).val from lt w ((hd w).mp hw))).trans_eq hk
  intro lt
  obtain ⟨⟨v,hv,eqv⟩,_⟩ := key_spec (x:=x) hu
  exact ⟨v,(both v).mpr hv,fun y hy => show (Mask.cellId m v).val < (Mask.cellId m y).val from
    eqv.trans_lt (lt.trans_le (key_spec (x:=y) ((hd y).mpr hy)).2)⟩

theorem shifted_segment (o : Ordered t D) (eq : D=L++d::F)
    (hi : i ∈ activeKeys t) (hd : labels t i d) :
    (shifted i t).fst.1.val = state t.fst.1.val L ∧
    (flip (shifted i t) i).val = state t.fst.1.val (L++[d]) := by
  have first (x : Cell m) :
      (shifted i t).fst.1.val x.1 x.2 = state t.fst.1.val L x.1 x.2 := by
    change (if earlier t i (circuit.key t x) then t.fst.2.val x.1 x.2 else t.fst.1.val x.1 x.2) = _
    by_cases h : H t.fst x.1 x.2 = true
    · simp only [earlier_spec o eq hi hd x h,state]
      have ne := (diff_iff _ _ _).mp h
      split
      · revert ne; cases t.fst.1.val x.1 x.2 <;> cases t.fst.2.val x.1 x.2 <;> decide
      rfl
    have same := not_ne_iff.mp (mt (diff_iff _ _ _).mpr h)
    have no : ¬covered L x.1 x.2 := by
      rintro ⟨e,he,hu⟩
      exact (o.plan.valid e (by simp [eq,he])).diff _ _ hu same
    simp [same,state,no]
  refine ⟨by funext a b; exact first (a,b),?_⟩
  funext a b
  have cv : covered (L++[d]) a b ↔ covered L a b ∨ d.used a b := by
    simp [covered,or_and_right,exists_or]
  have hh := flip_cell (shifted i t) i (a,b)
  simp only [shifted_keys,← hd (a,b)] at hh
  rw [hh]
  by_cases h : d.used a b
  · have diff := (o.plan.valid d (by simp [eq])).diff _ _ h
    have k : circuit.key t (a,b) = i := (hd (a,b)).mp h
    have no : earlier t i i ≠ true := by
      rw [ne_eq,earlier,decide_eq_true_eq]
      rintro ⟨x,hx,hlt⟩
      exact lt_irrefl _ (hlt _ hx)
    have e : (shifted i t).fst.2.val a b = t.fst.2.val a b := by
      change (if earlier t i (circuit.key t (a,b)) then t.fst.1.val a b else _) = _
      rw [k,ite_eq_right no]
    simp [h,e,state,cv]
    revert diff; cases t.fst.1.val a b <;> cases t.fst.2.val a b <;> decide
  simp only [state,cv,h,or_false,ite_false]
  exact first (a,b)

end Q8.Rev
