import DirectedKTV.WUCharge
import DirectedKTV.VGrid
import DirectedKTV.FMass

/-! A leg costs at most two and a square at most four times the product
of the two inverse incidence counts.  The double cover pays each
visible component once. -/
noncomputable section
namespace Undir.Rev
open Q8 Q8.Assemble Q8.Grid Q8.Sharp Q8.Partition Q8.Intervals BoxTags Project Finset
open Q8.Repair (Table Margin ham Compatible companion)
open Q8.Weighted (fw bw mass mult Pins mass_le)
open scoped Classical
variable {n : ℕ} {d : Margin n} {a : Arc n} {D L F : List (Arc n)}
    {t : Lift.Index d} {A B : State d} {G : State d → ℝ}

def toll (t : Lift.Index d) (a : Arc n) (i j : ℕ) :=
  2 * (Q8.Weighted.cost (Lift.full t) (a.u i) * Q8.Weighted.cost (Lift.full t) (a.v j))

theorem toll_eq (t : Lift.Index d) (a : Arc n) (i j : ℕ) (w : Corner) (u : Fin n) :
    toll t a i j = 2 * (mult (Lift.full t) (frame a i j w u u))⁻¹ := by
  rw [mult,mul_inv]
  rfl

theorem leg_grid (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (vis : Lift.Visible a L) (hg : lip t G)
    (raw : ∀ w : Corner, Bridge.Inside a.p a.q w →
      Raw d (grid t a L w) (a.a w.1) (a.b w.2))
    (P : Corner → State d)
    (val : ∀ w : Corner, Bridge.Inside a.p a.q w →
      d (a.b w.2) ≤ d (a.a w.1) →
      map d (a.a w.1) (a.b w.2) (grid t a L w) = (P w).val) :
    G (P (0,0))-G (P (a.p,a.q)) ≤ 4 * (fw (Lift.full t) a * bw (Lift.full t) a) := by
  have nn (i j) : 0 ≤ toll t a i j := by unfold toll Q8.Weighted.cost; positivity
  apply le_trans (b:=∑ i ∈ range a.p, ∑ j ∈ range a.q, (toll t a i j + toll t a i j))
  · apply Q8.Rev.grid d (o.plan.valid a (by simp [eq])) (fun w => G (P w)) _ _ nn nn
    · intro i j w p h1 h2 h3
      rw [toll_eq t a i j (ver j w) (a.u i)]
      apply leg (h:=true) (s:=a.u i) (x:=a.a w.1) (xp:=a.a (other i w.1)) (y:=a.b w.2)
        (j:=a.v j) (z:=a.b (other j w.2)) (A:=grid t a L w) (B:=grid t a L (hor i w))
        (M:=grid t a L (ver j w)) hg (raw _ p.inside) (raw _ (hp p).inside)
        h1 h2 (val _ p.inside h1) (val _ (hp p).inside h2) (horizontal o eq vis p)
        (start_bits o eq vis p).1 (finish_bits o eq vis p).1 (vertical o eq vis p) _
        (witness o eq vis (vp p) _ (raw _ (vp p).inside) h3)
      intro l
      change _ = (![a.u i,a.v j,a.u i,a.u i],
        ![a.a w.1,a.a (other i w.1),a.b (other j w.2),a.b (other j (other j w.2))])
      rw [invol p.xy.2]; rfl
    · intro i j w p h1 h2 h3
      rw [toll_eq t a i j (hor i w) (a.v j)]
      apply leg (h:=false) (s:=a.v j) (x:=a.b w.2) (xp:=a.b (other j w.2)) (y:=a.a w.1)
        (j:=a.u i) (z:=a.a (other i w.1)) (A:=grid t a L w) (B:=grid t a L (ver j w))
        (M:=grid t a L (hor i w)) hg (raw _ p.inside) (raw _ (vp p).inside)
        h1 h2 (val _ p.inside h1) (val _ (vp p).inside h2) (vertical o eq vis p)
        (start_bits o eq vis p).2 (finish_bits o eq vis p).2 (horizontal o eq vis p) _
        (witness o eq vis (hp p) _ (raw _ (hp p).inside) h3)
      intro l
      change _ = (![a.u i,a.v j,a.v j,a.v j],
        ![a.a (other i w.1),a.a (other i (other i w.1)),a.b w.2,a.b (other j w.2)])
      rw [invol p.xy.1]; rfl
  unfold fw bw toll
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  exact le_of_eq (by ring)
private theorem one (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    (hG : lip t G) (hc : Repair.Exact d d (state t.fst.1.val L))
    (ha : A.val = Sym t.fst.1.val (state t.fst.1.val L)) :
    Repair.Exact d d (state t.fst.1.val (L ++ [a])) ∧
    ∃ B : State d, B.val = Sym t.fst.1.val (state t.fst.1.val (L ++ [a])) ∧
      G A - G B ≤ 4 * (fw (Lift.full t) a * bw (Lift.full t) a) := by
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

    let P := fun w : Corner =>
      if h : Exact d (map d (a.a w.1) (a.b w.2) (grid t a L w)) then
        (⟨_,h⟩ : State d) else A
    have val (w : Corner) (u : Bridge.Inside a.p a.q w) (ord : d (a.b w.2) ≤ d (a.a w.1)) :
        map d (a.a w.1) (a.b w.2) (grid t a L w) = (P w).val := by
      unfold P
      rw [dite_eq_left (repaired (realRaw w u) ord)]
    have ini : P (0,0) = A := by
      have e := val (0,0) ⟨Nat.zero_le _,Nat.zero_le _⟩ (by simp [hd.hs])
      change map d (a.a 0) (a.b 0) _ = _ at e
      rw [hd.hs,map_self] at e
      exact Subtype.ext (e.symm.trans ha.symm)
    have last : P (a.p,a.q) = B := by
      have e := val (a.p,a.q) ⟨le_rfl,le_rfl⟩ (by simp [hd.ht])
      change map d (a.a a.p) (a.b a.q) _ = _ at e
      rw [hd.ht,map_self] at e
      exact Subtype.ext e.symm
    refine ⟨B,hend,?_⟩
    rw [←ini,←last]
    exact leg_grid o eq vis hG realRaw P val
  · refine ⟨A,?_,?_⟩
    · have e := skip_sym o.plan eq t.fst.1.property.toGraph hidden
        (show Bridge.Inside a.p a.q (a.p,a.q) from ⟨le_rfl,le_rfl⟩)
      rw [finish] at e
      exact ha.trans e.symm
    rw [sub_self]
    unfold fw bw Q8.Weighted.cost
    positivity

theorem route (t : Lift.Index d) (g : State d → ℝ)
    (hg : lip t g) :
    g t.fst.1 - g t.fst.2 ≤ (n:ℝ)^2 := by
  let T := Lift.full t
  have nn (u : Arc n) : 0 ≤ fw T u + bw T u := by
    unfold fw bw Q8.Weighted.cost
    positivity
  have nonneg (F : List (Arc n)) : 0 ≤ mass T F := List.sum_nonneg (by
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    exact nn _)
  obtain ⟨D,o⟩ := ordered_exists (Lift.full t) (Orbit.orbit_arc _)
  let X := t.fst.1.val
  have go (F L : List (Arc n)) (eq : D = L ++ F)
      (hc : Repair.Exact d d (state X L)) (A : State d) (ha : A.val = Sym X (state X L)) :
      g A - g t.fst.2 ≤ (mass T F)^2 := by
    induction F generalizing L A with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      have last : state X D = t.fst.2.val := o.plan.final
      rw [last,sym_finish t.fst.2.property.toGraph] at ha
      rw [show A = t.fst.2 from Subtype.ext ha]
      rw [sub_self]
      positivity
    | cons a F ih =>
      obtain ⟨next,B,hb,step⟩ := one o eq (G:=g) hg hc ha
      have nx := ih (L ++ [a]) (by simpa using eq) next B hb
      have add : mass T (a::F) = (fw T a + bw T a) + mass T F := by simp [mass]
      rw [add]
      change g A - g B ≤ 4 * (fw T a * bw T a) at step
      nlinarith only [step,nx,sq_nonneg (fw T a-bw T a),mul_nonneg (nn a) (nonneg F)]
  have hs : state X [] = X := by funext i j; simp [state,covered]
  have st : Repair.Exact d d X := (Lift.full t).fst.1.property
  have w := go D [] (by simp) (by rw [hs]; exact st) t.fst.1
    (by rw [hs,sym_eq t.fst.1.property.toGraph])
  exact w.trans (pow_le_pow_left₀ (nonneg D) (mass_le o) 2)
end Undir.Rev
