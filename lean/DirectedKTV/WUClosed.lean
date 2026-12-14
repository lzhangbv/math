import DirectedKTV.WUPrefix
import DirectedKTV.VSum

/-! Locate the segment at the first representative arc and align its two
endpoints with the recoloured Walsh edge. The remaining transpose arc
of the same circuit is never charged separately. -/
noncomputable section
namespace Undir.SignCube
open Q8 Q8.Orbit Q8.Incidence Q8.Rev Q8.Partition Q8.Assemble DirectedMix Finset
open Q8.Repair (Margin Table)
open Q8.Weighted (fw bw mult)
open Undir.Rev (bill lip)
open private Undir.Rev.one from DirectedKTV.WUWalk
open private Undir.Rev.nn Undir.Rev.pos from DirectedKTV.WUCompare
open scoped Classical
variable {n : ℕ} {d : Margin n} {t : Lift.Index d} {i : Fin (n^2)}
    {a : Arc n} {D L F : List (Arc n)}

theorem prefix_value (o : Ordered (Lift.full t) D) (inc : ∀ a ∈ L, a ∈ D) (u v : Fin n) :
    Sym t.fst.1.val (state t.fst.1.val L) u v =
      if covered L u v ∨ covered L v u then t.fst.2.val u v else t.fst.1.val u v := by
  have g (j k : Fin n) (h : covered L j k) : t.fst.1.val j k ≠ t.fst.2.val j k := by
    obtain ⟨b,hb,hb'⟩ := h
    exact (o.plan.valid b (inc b hb)).diff j k hb'
  by_cases h : covered L u v
  · have ne := g u v h
    simp only [Sym,state,h,ite_true,true_or]
    revert ne
    cases t.fst.1.val u v <;> cases t.fst.2.val u v <;> simp
  by_cases k : covered L v u
  · have ne := g v u k
    rw [t.fst.1.property.sym v u,t.fst.2.property.sym v u] at ne
    simp only [Sym,state,h,k,ite_true,ite_false,or_true,t.fst.1.property.sym v u]
    revert ne
    cases t.fst.1.val u v <;> cases t.fst.2.val u v <;> simp
  simp [Sym,state,h,k,t.fst.1.property.sym v u]

theorem aligned (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    {x : Cell n} (hx : a.used x.1 x.2) (ki : label t x = i)
    (mn : ∀ y : Cell n, marked t y → label t y = i → Mask.cellId n x ≤ Mask.cellId n y) :
    (prior i t).fst.1.val = Sym t.fst.1.val (state t.fst.1.val L) ∧
    (SignCube.flip (prior i t) i).val = Sym t.fst.1.val (state t.fst.1.val (L ++ [a])) := by
  constructor
  · funext u v
    rw [prefix_value o (fun b hb => by simp [eq,hb])]
    change (if earlier i t (label t (u,v)) then t.fst.2.val u v else t.fst.1.val u v) = _
    simp only [prior_test o eq hx ki mn]
  funext u v
  have inc (b) (hb : b ∈ L ++ [a]) : b ∈ D := by simp at hb; simp [eq]; tauto
  rw [prefix_value o inc,flip_cell (prior i t) i (u,v)]
  change (if label (prior i t) (u,v) = i then (prior i t).fst.2.val u v else (prior i t).fst.1.val u v) = _
  rw [label_prior]
  have join (j k) : covered (L ++ [a]) j k ↔ covered L j k ∨ a.used j k := by
    simp [covered,or_and_right,exists_or]
  have e : label t (u,v) = i ↔ a.used u v ∨ a.used v u := by
    rw [←ki]
    exact on_arc o (by simp [eq]) hx (u,v)
  by_cases he : label t (u,v) = i
  · rw [ite_eq_left he,ite_eq_left (show covered (L ++ [a]) u v ∨ covered (L ++ [a]) v u by
      rw [join,join];exact (e.mp he).imp Or.inr Or.inr)]
    change (if earlier i t (label t (u,v)) then t.fst.1.val u v else t.fst.2.val u v) = _
    rw [he]
    apply ite_eq_right
    unfold earlier
    rw [decide_eq_true_eq]
    rintro ⟨y,hy,ky,p⟩
    exact lt_irrefl _ (p y hy ky)
  rw [ite_eq_right he]
  change (if earlier i t (label t (u,v)) then t.fst.2.val u v else t.fst.1.val u v) = _
  obtain ⟨h1,h2⟩ := not_or.mp (mt e.mpr he)
  simp only [prior_test o eq hx ki mn,join,h1,h2,or_false]

theorem prefix_feasible (o : Ordered (Lift.full t) D) (eq : D = L ++ F) :
    Repair.Exact d d (state t.fst.1.val L) ∧
      ∃ A : State d, A.val = Sym t.fst.1.val (state t.fst.1.val L) := by
  induction L using List.reverseRecOn generalizing F with
  | nil =>
    have hs : state t.fst.1.val [] = t.fst.1.val := by funext i j; simp [state,covered]
    rw [hs,sym_eq t.fst.1.property.toGraph]
    exact ⟨(Lift.full t).fst.1.property,t.fst.1,rfl⟩
  | append_singleton L a ih =>
    rw [List.append_assoc,List.singleton_append] at eq
    obtain ⟨hc,A,ha⟩ := ih eq
    have zero : lip t (fun _ => 0) := by
      intro x y k hk ht
      rw [sub_self,abs_zero];unfold mult;positivity
    obtain ⟨e,B,b,_⟩ := Undir.Rev.one o eq zero hc ha
    exact ⟨e,B,b⟩

def fee (t : Lift.Index d) (a : Arc n) := 4 * (fw (Lift.full t) a * bw (Lift.full t) a)
def work (t : Lift.Index d) (f : State d → ℝ) := ∑ x, ∑ y, bill t x y * diff f x y

theorem segment_bound (f : State d → ℝ) (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    {x : Cell n} (hx : a.used x.1 x.2) (ki : label t x = i)
    (mn : ∀ y : Cell n, marked t y → label t y = i → Mask.cellId n x ≤ Mask.cellId n y) :
    segment f t i ≤ fee t a * work t f := by
  obtain ⟨left,right⟩ := aligned o eq hx ki mn
  have hc := (prefix_feasible o eq).1
  apply transfer_nn _ _ _ (Undir.Rev.nn t) _ (by unfold fee fw bw Q8.Weighted.cost; positivity)
  intro g test
  have hg : lip t g := by
    intro X Y k hk ht
    have copy := ht
    obtain ⟨_,_,_,_,_,hp,_,_⟩ := copy
    have u := Undir.Rev.pos _ hp.ha
    have v := Undir.Rev.pos _ hp.hb
    have pm : 0 < mult (Lift.full t) k.box := by unfold mult; positivity
    have sub : mult (Lift.full t) k.box ≤ bill t X Y :=
      single_le_sum (f:=fun q : Undir.Rev.Key n => mult (Lift.full t) q.box)
        (fun _ _ => by unfold mult; positivity) (mem_filter.mpr ⟨hk,ht⟩)
    apply (test X Y (pm.trans_le sub)).trans
    simpa only [one_div] using one_div_le_one_div_of_le pm sub
  obtain ⟨_,B,hb,le⟩ := Undir.Rev.one o eq hg hc left
  rw [show SignCube.flip (prior i t) i = B from Subtype.ext (right.trans hb.symm)]
  exact le

end Undir.SignCube
