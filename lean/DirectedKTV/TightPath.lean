import DirectedKTV.TwoSided
import DirectedKTV.Five
import DirectedKTV.Half
import DirectedKTV.PanePath
noncomputable section
namespace Q8.Tight
open Grid Bridge Intervals Repair Moves Classical Assemble Orbit Incidence Partition LocalShort Kernel Sharp
variable {n : ℕ} {r c : Margin n} {A B C : Table n}
variable {d : Arc n} {t : Index r c} {D L F : List (Arc n)}
def Hit5 (t : Index r c) (U V : Table n) :=
  Exact r c U ∧ Exact r c V ∧ Legal U V ∧
    ∀ hu hv, ∃ a, Valid5 a (⟨U,hu⟩ : State r c) ⟨V,hv⟩ t

private theorem link {e f : Edge} {l m : Fin n} (o : Ordered t D) (eq : D = L ++ d :: F)
    (st : Circuit t.fst.1.val t.fst.2.val A d.p d.q d.S d.T)
    (ha : A = state t.fst.1.val L)
    (sr : Share d.p d.q e f) (raw : Raw r c (d.grid A e.2) (d.a e.2.1) (d.b e.2.2))
    (ord : c (d.a e.2.1) ≤ c (d.b e.2.2))
    (be : Fixed r c d A e l B) (cf : Fixed r c d A f m C) :
    TwoSided.Trail (Hit5 t) 3 B C := by
  have dist : ham B C ≤ 8 := by
    have a := be.2.1
    have b := cf.2.1
    rw [ham_symm] at b
    have u := share_ham (Z:=d.grid A) st.unit sr
    have := ham_tri B (d.grid A e.1) C
    have := ham_tri (d.grid A e.1) (d.grid A f.1) C
    omega
  obtain ⟨i,hi,j,hj,he,hf⟩ := sr
  have place : Place d i j e.2 := ⟨hi,hj,(corners he).2⟩
  let b := frame d i j e.2 l m
  let Z := d.grid A e.2
  have single (g : Edge) (a : Fin n) (D' : Table n) (side : Side i j g)
      (ok : Fixed r c d A g a D') (ha : Has b.1 a) : localTo b Z D' := by
    obtain ⟨x,y⟩ := colsAt place (corners side).1 l m
    apply Within.trans (sqLocal place (corners side).1 l m st)
    intro s k ne
    obtain ⟨rfl,hk|hk⟩ := ok.2.2.2 s k ne
    · exact ⟨ha,hk.symm ▸ x⟩
    · exact ⟨ha,hk.symm ▸ y⟩
  have wb := single e l B he be ⟨2,rfl⟩
  have wc := single f m C hf cf ⟨3,rfl⟩
  obtain ⟨U,V,hU,hV,bu,uv,vc,wu,wv⟩ :=
    connector be.1 cf.1 dist (Within.trans (Within.sym wb) wc)
  have step {I J : Table n} (hI : Exact r c I) (hJ : Exact r c J)
      (wi : localTo b Z I) (wj : localTo b Z J) (le : I = J ∨ Legal I J) :
      TwoSided.Trail (Hit5 t) 1 I J := by
    apply TwoSided.Trail.single
    refine le.imp_right fun g => ⟨hI,hJ,g,?_⟩
    intro h₁ h₂
    subst A
    exact make5 o eq place raw ord (l:=l) (m:=m) (Within.trans (Within.sym wi) wj) (Within.sym wi)
  have u := Within.trans wb wu
  have v := Within.trans wb wv
  exact ((step be.1 hU wb u bu).trans (step hU hV u v uv)).trans (step hV cf.1 v wc vc)
private theorem one (o : Ordered t D) (eq : D = L ++ d :: F)
    (hA : Exact r c (state t.fst.1.val L)) :
    Exact r c (state t.fst.1.val (L ++ [d])) ∧
      TwoSided.Trail (Hit5 t) (3*(d.p*d.q)) (state t.fst.1.val L) (state t.fst.1.val (L ++ [d])) := by
  let A := state t.fst.1.val L
  have hd := o.plan.valid d (by simp [eq])
  obtain ⟨st,finish⟩ := o.plan.active eq
  have hc : Compatible t.fst.1.val t.fst.2.val A := by
    intro i j hij
    have no : ¬covered L i j := by
      rintro ⟨g,hg,hu⟩
      exact (o.plan.valid g (by simp [eq,hg])).diff i j hu hij
    simp [A,state,no]
  have raw (w : Corner) (hw : Inside d.p d.q w) :
      Raw r c (d.grid A w) (d.a w.1) (d.b w.2) :=
    (raw_intervals (u:=d.u) (v:=d.v) hA hc hd.hs st w hw).1

  let cert := fun w : Corner =>
    Raw r c (d.grid A w) (d.a w.1) (d.b w.2) ∧ c (d.a w.1) ≤ c (d.b w.2)
  have fin : Exact r c (state t.fst.1.val (L ++ [d])) := by
    obtain ⟨_,U,hU,_,h',_⟩ := localRepair (raw (d.p,d.q) ⟨le_rfl,le_rfl⟩)
      (by simp [hd.ht])
    rw [h' hd.ht,finish] at hU
    exact hU
  refine ⟨fin,TwoSided.cross hd.hp hd.hq (fun i => c (d.a i)) (fun j => c (d.b j))
    (congrArg c hd.hs) (congrArg c hd.ht) hd.ha hd.hb (Fixed r c d A) cert ?_ ?_ ?_ ?_ ?_⟩
  · intro e he plus
    exact localRepair (raw e.1 (bounds he).1) plus
  · intro e he minus
    exact ⟨raw e.2 (bounds he).2,minus⟩
  · intro _ _ h
    exact h.2.2.1 hd.hs
  · intro _ _ h
    exact (h.2.2.1 hd.ht).trans finish
  · intro e f u v x y sq hc h g
    exact link o eq st rfl sq hc.1 hc.2 h g
theorem full (o : Ordered t D) :
    TwoSided.Trail (Hit5 t) (3*(n*(n-1))^2/16) t.fst.1.val t.fst.2.val := by
  have go (F L : List (Arc n)) (eq : D = L ++ F) (hA : Exact r c (state t.fst.1.val L)) :
      TwoSided.Trail (Hit5 t) (3*(steps F)^2/4) (state t.fst.1.val L) t.fst.2.val := by
    induction F generalizing L with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      rw [o.plan.final]
      exact .nil _ _
    | cons d F ih =>
      obtain ⟨hB,w⟩ := one o eq hA
      have nx := ih (L ++ [d]) (by simpa using eq) hB
      apply (w.trans nx).mono
      have eqk : steps (d :: F) = d.p + d.q + steps F := by simp [steps,Arc.k]
      rw [eqk]
      have sq : 4*(d.p*d.q) ≤ (d.p+d.q)^2 := by
        nlinarith [sq_nonneg ((d.p:ℤ)-d.q)]
      have inc : (d.p+d.q)^2+(steps F)^2 ≤ (d.p+d.q+steps F)^2 := by nlinarith
      omega
  have hs : state t.fst.1.val [] = t.fst.1.val := by funext i j; simp [state,covered]
  have w := go D [] (by simp) (by rw [hs]; exact t.fst.1.property)
  rw [hs] at w
  apply w.mono

  have b := Half.double_steps o.plan t.fst.1.property t.fst.2.property
  have hh := Nat.pow_le_pow_left b 2
  rw [Nat.mul_pow] at hh
  norm_num at hh
  omega
end Q8.Tight
