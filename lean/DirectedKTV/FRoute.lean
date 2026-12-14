import DirectedKTV.FGrid
noncomputable section
namespace Q8.Weighted
open Grid Bridge Intervals Repair Moves Classical Assemble Orbit Incidence Partition LocalShort Kernel Sharp Tight Finset
variable {n : ℕ} {r c : Margin n} {A B C : Table n}
variable {d : Arc n} {t : Index r c} {D L F : List (Arc n)}

private theorem pinned {i j : ℕ} {w : Corner} (o : Ordered t D)
    (hd : d ∈ D) (p : Place d i j w) (l m : Fin n) :
    Pins t (frame d i j w l m) := by
  have vd := o.plan.valid d hd
  have lk := o.linked d hd
  have sf := (p.first _ _).mp ⟨rfl,.inl rfl⟩
  have bt := (p.second _ _).mp ⟨rfl,.inl rfl⟩
  have bt' := (p.second _ _).mp ⟨rfl,.inr rfl⟩
  have a := congrArg Prod.snd (lk.rowS i p.hi)
  have b := congrArg Prod.snd (lk.rowT j p.hj)
  change atCell t (.inl (d.u i)) (d.a i) = d.a (i+1) at a
  change atCell t (.inl (d.v j)) (d.b (j+1)) = d.b j at b
  have sep (x : Fin n) (hx : (d.T j).touches (d.v j) x) :
      (d.u i,d.a w.1) ≠ (d.v j,x) := by
    intro eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    exact vd.steps.disjFB i p.hi j p.hj _ _ sf (by rw [u,v]; exact hx)
  refine ⟨(diff_iff t _ _).mpr (vd.diff _ _ (.inl ⟨i,p.hi,sf⟩)),
    (diff_iff t _ _).mpr (vd.diff _ _ (.inr ⟨j,p.hj,bt⟩)),?_,?_,sep _ bt,sep _ bt'⟩
  · change atCell t (.inl (d.u i)) (d.a w.1) = d.a (other i w.1)
    rcases p.xy.1 with h|h
    · simpa [other,h] using a
    · simp [other,h,← a,atCell_inv t (.inl (d.u i)) _]
  · change atCell t (.inl (d.v j)) (d.b w.2) = d.b (other j w.2)
    rcases p.xy.2 with h|h
    · simp [other,h,← b,atCell_inv t (.inl (d.v j)) _]
    · simpa [other,h] using b

private theorem make_pin {U V : State r c} {D L F : List (Arc n)} {d : Arc n} {i j : ℕ} {w : Grid.Corner} {l m : Fin n}
    (h : Ordered t D) (eq : D = L ++ d :: F) (p : Place d i j w)
    (raw : Raw r c (d.grid (state t.fst.1.val L) w) (d.a w.1) (d.b w.2))
    (ord : c (d.a w.1) ≤ c (d.b w.2))
    (cov : localTo (frame d i j w l m) U.val V.val)
    (loc : localTo (frame d i j w l m) U.val (d.grid (state t.fst.1.val L) w)) :
    ∃ a, Valid5 a U V t ∧ a.b = frame d i j w l m := by
  let b := frame d i j w l m
  let Z := d.grid (state t.fst.1.val L) w
  refine ⟨⟨b,Z,companion t.fst.1.val t.fst.2.val Z,t.fst.1.val (root b).1 (root b).2⟩,
    ⟨⟨cov,loc,p.entries l m h.plan eq,raw,ord,rfl,h.plan.prefix_compatible eq p.inside,
    opposite p h eq l m,rfl,d,h.component d (by simp [eq]) _ (p.used l m),p.used l m,?_⟩,?_⟩,rfl⟩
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


def lip (t : Index r c) (g : Table n → ℝ) :=
  ∀ (x y : State r c) (b : Box n), tag t x y b → g x.val - g y.val ≤ (mult t b)⁻¹
variable {g : Table n → ℝ}
private theorem link {e f : Edge} {l m : Fin n} (o : Ordered t D) (eq : D = L ++ d :: F)
    (st : Circuit t.fst.1.val t.fst.2.val A d.p d.q d.S d.T)
    (ha : A = state t.fst.1.val L)
    {i j : ℕ} (hi : i < d.p) (hj : j < d.q) (he : Side i j e) (hf : Side i j f) (raw : Raw r c (d.grid A e.2) (d.a e.2.1) (d.b e.2.2))
    (ord : c (d.a e.2.1) ≤ c (d.b e.2.2))
    (be : Fixed r c d A e l B) (cf : Fixed r c d A f m C) :
    ∀ {_g : Table n → ℝ}, lip t _g →
      _g B - _g C ≤ 3 * (Weighted.cost t (d.u i) * Weighted.cost t (d.v j)) := by
  intro G lipG
  have sr : Share d.p d.q e f := ⟨i,hi,j,hj,he,hf⟩
  have dist : ham B C ≤ 8 := by
    have a := be.2.1
    have b := cf.2.1
    rw [ham_symm] at b
    have u := share_ham (Z:=d.grid A) st.unit sr
    have := ham_tri B (d.grid A e.1) C
    have := ham_tri (d.grid A e.1) (d.grid A f.1) C
    omega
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
  let k := Weighted.cost t (d.u i) * Weighted.cost t (d.v j)
  have step {I J : Table n} (hI : Exact r c I) (hJ : Exact r c J)
      (wi : localTo b Z I) (wj : localTo b Z J) (le : I = J ∨ Legal I J) :
      G I - G J ≤ k := by
    rcases le with rfl | leg
    · rw [sub_self]
      unfold k Weighted.cost
      positivity
    have tagg : tag t ⟨I,hI⟩ ⟨J,hJ⟩ b := by
      refine ⟨leg,pinned o (by simp [eq]) place l m,?_⟩
      subst A
      exact make_pin (U:=⟨I,hI⟩) (V:=⟨J,hJ⟩) o eq place raw ord (l:=l) (m:=m) (Within.trans (Within.sym wi) wj) (Within.sym wi)
    have g := lipG _ _ _ tagg
    rw [mult,mul_inv] at g
    exact g
  have u := Within.trans wb wu
  have v := Within.trans wb wv
  change _ ≤ 3*k
  linarith only [step be.1 hU wb u bu,step hU hV u v uv,step hV cf.1 v wc vc]

private theorem one (o : Ordered t D) (eq : D = L ++ d :: F)
    (hA : Exact r c (state t.fst.1.val L)) :
    ∀ {G : Table n → ℝ}, lip t G → Exact r c (state t.fst.1.val (L ++ [d])) ∧
      G (state t.fst.1.val L) - G (state t.fst.1.val (L ++ [d])) ≤ 3 * (fw t d * bw t d) := by
  intro G lipG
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

  have fin : Exact r c (state t.fst.1.val (L ++ [d])) := by
    obtain ⟨_,U,hU,_,h',_⟩ := localRepair (raw (d.p,d.q) ⟨le_rfl,le_rfl⟩)
      (by simp [hd.ht])
    rw [h' hd.ht,finish] at hU
    exact hU
  refine ⟨fin,?_⟩
  have est := grid_drop hd.hp hd.hq (fun i => c (d.a i)) (fun j => c (d.b j))
    (congrArg c hd.hs) (congrArg c hd.ht) hd.ha hd.hb (Fixed r c d A)
    (fun e he plus => localRepair (raw e.1 (bounds he).1) plus) G A
    (state t.fst.1.val (L ++ [d])) (fun _ _ h => h.2.2.1 hd.hs)
    (fun _ _ h => (h.2.2.1 hd.ht).trans finish)
    (fun i j => 3 * (Weighted.cost t (d.u i) * Weighted.cost t (d.v j)))
    (by intros; unfold Weighted.cost; positivity)
    (fun i hi j hj e f l m x y he hf ord h g =>
      link o eq st rfl hi hj he hf (raw _ (show Inside d.p d.q e.2 from ?_)) ord h g lipG)
  · unfold fw bw
    simp only [sum_mul,mul_sum]
    rw [sum_comm]
    exact est
  rcases he with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)|(rfl|rfl)
  all_goals constructor <;> simp <;> omega

theorem route (o : Ordered t D) (hg : lip t g) :
    g t.fst.1.val - g t.fst.2.val ≤ 3/4 * (mass t D)^2 := by
  have go (F L : List (Arc n)) (eq : D = L ++ F) (hA : Exact r c (state t.fst.1.val L)) :
      g (state t.fst.1.val L) - g t.fst.2.val ≤ 3/4 * (mass t F)^2 := by
    induction F generalizing L with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      rw [o.plan.final,sub_self]
      positivity
    | cons d F ih =>
      obtain ⟨hB,w⟩ := one o eq hA hg
      have nx := ih (L ++ [d]) (by simpa using eq) hB
      have add : mass t (d::F) = (fw t d + bw t d) + mass t F := by simp [mass]
      rw [add]
      have nn (u : Arc n) : 0 ≤ fw t u + bw t u := by
        unfold fw bw Weighted.cost
        positivity
      have nn' : 0 ≤ mass t F := List.sum_nonneg (by
        intro a ha
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
        exact nn _)
      nlinarith only [w,nx,sq_nonneg (fw t d-bw t d),mul_nonneg (nn d) nn']
  have hs : state t.fst.1.val [] = t.fst.1.val := by funext i j; simp [state,covered]
  simpa only [hs] using go D [] (by simp) (by rw [hs]; exact t.fst.1.property)
end Q8.Weighted
