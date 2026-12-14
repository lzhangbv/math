import DirectedKTV.UFix
import DirectedKTV.ULiftSkip
import DirectedKTV.Half

/-! Project a paired directed walk. Only the earlier of a component and
its transpose contributes a nonempty walk. The directed prefix is carried
as an auxiliary object and has the original row and column sums. -/
noncomputable section
namespace Undir.Project
open Q8 Q8.Assemble Q8.Grid Q8.Sharp Q8.Partition Q8.Intervals BoxTags
open Q8.Repair (Table Margin ham Compatible companion)
open scoped Classical
variable {n : ℕ} {d : Margin n} {a : Arc n} {D L F : List (Arc n)}
    {t : Lift.Index d} {e f : Edge} {l m : Fin n} {A B C : State d}

abbrev grid (t : Lift.Index d) (a : Arc n) (L : List (Arc n)) (w : Corner) :=
  Sym t.fst.1.val (a.grid (state t.fst.1.val L) w)

private theorem link (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L)
    (sr : Share a.p a.q e f)
    (neg : Raw d (grid t a L e.2) (a.a e.2.1) (a.b e.2.2))
    (ord : d (a.a e.2.1) ≤ d (a.b e.2.2))
    (be : At (grid t a L e.1) (a.a e.1.1) (a.b e.1.2) l B)
    (cf : At (grid t a L f.1) (a.a f.1.1) (a.b f.1.2) m C) :
    TwoSided.Trail (Price.W t) 3 B C := by
  have st := (o.plan.active eq).1
  have dist : ham B.val C.val ≤ 16 := by
    let Z := a.grid (state t.fst.1.val L)
    have u : ham (Z e.1) (Z f.1) ≤ 4 := Bridge.share_ham (Z:=Z) st.unit sr
    have v : ham (grid t a L e.1) (grid t a L f.1) ≤ 8 :=
      (sym_ham _ (Z e.1) (Z f.1)).trans (Nat.mul_le_mul_left 2 u)
    have b := fix_ham be
    rw [Repair.ham_symm] at b
    have c := fix_ham cf
    have j := Repair.ham_tri B.val (grid t a L e.1) C.val
    have k := Repair.ham_tri (grid t a L e.1) (grid t a L f.1) C.val
    omega
  obtain ⟨i,hi,j,hj,he,hf⟩ := sr
  have place : Place a i j e.2 := ⟨hi,hj,(corners he).2⟩
  let b := frame a i j e.2 l m
  let R := grid t a L e.2
  have inBox (g : Edge) (z : Fin n) (P : State d)
      (side : Side i j g) (fixed : At (grid t a L g.1) (a.a g.1.1) (a.b g.1.2) z P)
      (hz : Has b.1 z) : Confined b R P.val := by
    obtain ⟨hx,hy⟩ := colsAt place (corners side).1 l m
    exact conf_trans (square (sqLocal place (corners side).1 l m st)) (fix_conf fixed hz hx hy)
  have ub := inBox e l B he be ⟨2,rfl⟩
  have vc := inBox f m C hf cf ⟨3,rfl⟩
  have both : Inside (pool b) B C := conf_trans (conf_sym ub) vc
  refine attach (short_connector both dist) ub ?_
  intro P Q sw sub h
  have v := Lift.visibility o eq vis place.inside
  have ag : Compatible t.fst.1.val t.fst.2.val R :=
    sym_comp t.fst.1.property.toGraph t.fst.2.property.toGraph
      (o.plan.prefix_compatible eq place.inside)
  exact ⟨sw,b,h,R,_,_,Record.make o eq place l m v,sub,
    comp_raw t.fst.1.property t.fst.2.property neg ag,ord⟩

private theorem one (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (hc : Repair.Exact d d (state t.fst.1.val L))
    (ha : A.val = Sym t.fst.1.val (state t.fst.1.val L)) :
    Repair.Exact d d (state t.fst.1.val (L ++ [a])) ∧
    ∃ B : State d, B.val = Sym t.fst.1.val (state t.fst.1.val (L ++ [a])) ∧
      TwoSided.Trail (Price.W t) (3*(a.p*a.q)) A B := by
  let X := t.fst.1.val
  let Y := t.fst.2.val
  let Z := a.grid (state X L)
  have hd := o.plan.valid a (by simp [eq])
  obtain ⟨st,finish⟩ := o.plan.active eq
  have cp : Compatible X Y (state X L) := by
    intro i j h
    have off : ¬covered L i j := by
      rintro ⟨g,hg,hu⟩
      exact (o.plan.valid g (by simp [eq,hg])).diff i j hu h
    simp [state,off]
  have raw (w : Corner) (hw : Bridge.Inside a.p a.q w) :
      Repair.Raw d d (Z w) (a.a w.1) (a.b w.2) :=
    (raw_intervals (u:=a.u) (v:=a.v) hc cp hd.hs st w hw).1
  have final : Repair.Exact d d (state X (L ++ [a])) := by
    have h := raw (a.p,a.q) ⟨le_rfl,le_rfl⟩
    change Repair.Raw d d (Z (a.p,a.q)) (a.a a.p) (a.b a.q) at h
    rw [hd.ht] at h
    have g : Repair.Exact d d (Z (a.p,a.q)) :=
      ⟨h.diag,h.rows,fun j => Nat.add_right_cancel (h.cols j)⟩
    exact (show Z (a.p,a.q) = state X (L ++ [a]) from finish) ▸ g
  refine ⟨final,?_⟩
  rcases Lift.dichotomy o eq with vis|hidden
  · have hs : Exact d (Sym X (state X L)) := ha ▸ A.property
    have realRaw (w : Corner) (hw : Bridge.Inside a.p a.q w) :
        Raw d (grid t a L w) (a.a w.1) (a.b w.2) :=
      sym_raw o.plan eq t.fst.1.property.toGraph hc hs vis
        (fun _ _ u => Lift.apart o (by simp [eq]) u) hw (raw w hw)
    have fin := realRaw (a.p,a.q) ⟨le_rfl,le_rfl⟩
    change Raw d (grid t a L (a.p,a.q)) (a.a a.p) (a.b a.q) at fin
    rw [hd.ht] at fin
    let B : State d := ⟨grid t a L (a.p,a.q),fin.toGraph,fun j => Nat.add_right_cancel (fin.cols j)⟩
    have hend : B.val = Sym X (state X (L ++ [a])) := congrArg (Sym X) finish
    let fixed := fun (g : Edge) (u : Fin n) (P : State d) =>
      At (grid t a L g.1) (a.a g.1.1) (a.b g.1.2) u P
    let cert := fun w : Corner =>
      Raw d (grid t a L w) (a.a w.1) (a.b w.2) ∧ d (a.a w.1) ≤ d (a.b w.2)
    refine ⟨B,hend,TwoSided.cross hd.hp hd.hq (fun i => d (a.a i)) (fun j => d (a.b j))
      (congrArg d hd.hs) (congrArg d hd.ht) hd.ha hd.hb fixed cert ?_ ?_ ?_ ?_ ?_⟩
    · intro g h plus
      obtain ⟨u,P,hp,rest⟩ := repair (realRaw g.1 (Bridge.bounds h).1) plus
      exact ⟨u,⟨P,hp⟩,rest⟩
    · intro g h neg
      exact ⟨realRaw g.2 (Bridge.bounds h).2,neg⟩
    · intro u P h
      exact Subtype.ext ((h.1 hd.hs).trans ha.symm)
    · intro u P h
      exact Subtype.ext (h.1 hd.ht)
    · intro g k u v P Q sh h hP hQ
      exact link o eq vis sh h.1 h.2 hP hQ
  · refine ⟨A,?_,TwoSided.Trail.nil _ _⟩
    have e := skip_sym o.plan eq t.fst.1.property.toGraph hidden
      (show Bridge.Inside a.p a.q (a.p,a.q) from ⟨le_rfl,le_rfl⟩)
    rw [finish] at e
    exact ha.trans e.symm

/-- Route every pair, with one copy of the pairing at each undirected vertex. -/
theorem trails (t : Lift.Index d) :
    TwoSided.Trail (Price.W t) (3*n^4/16) t.fst.1 t.fst.2 := by
  obtain ⟨D,o⟩ := ordered_exists (Lift.full t) (Orbit.orbit_arc _)
  let X := t.fst.1.val
  have go (F L : List (Arc n)) (eq : D = L ++ F)
      (hc : Repair.Exact d d (state X L)) (A : State d) (ha : A.val = Sym X (state X L)) :
      TwoSided.Trail (Price.W t) (3*(steps F)^2/4) A t.fst.2 := by
    induction F generalizing L A with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      have last : state X D = t.fst.2.val := o.plan.final
      rw [last,sym_finish t.fst.2.property.toGraph] at ha
      rw [show A = t.fst.2 from Subtype.ext ha]
      exact .nil _ _
    | cons a F ih =>
      obtain ⟨next,B,hb,step⟩ := one o eq hc ha
      have nx := ih (L ++ [a]) (by simpa using eq) next B hb
      apply (step.trans nx).mono
      have eqk : steps (a :: F) = a.p + a.q + steps F := by simp [steps,Arc.k]
      rw [eqk]
      have sq : 4*(a.p*a.q) ≤ (a.p+a.q)^2 := by
        nlinarith [sq_nonneg ((a.p:ℤ)-a.q)]
      have inc : (a.p+a.q)^2+(steps F)^2 ≤ (a.p+a.q+steps F)^2 := by nlinarith
      omega
  have hs : state X [] = X := by funext i j; simp [state,covered]
  have st : Repair.Exact d d X := (Lift.full t).fst.1.property
  have w := go D [] (by simp) (by rw [hs]; exact st) t.fst.1
    (by rw [hs,sym_eq t.fst.1.property.toGraph])
  apply w.mono
  have b := Half.double_steps o.plan (Lift.full t).fst.1.property (Lift.full t).fst.2.property
  have k : 2*steps D ≤ n^2 := b.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h := Nat.pow_le_pow_left k 2
  rw [Nat.mul_pow,← Nat.pow_mul] at h
  norm_num at h
  omega
end Undir.Project
