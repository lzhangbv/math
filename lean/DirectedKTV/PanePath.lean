import DirectedKTV.Ledger
import DirectedKTV.Simple
import DirectedKTV.Orbit
noncomputable section
namespace Q8.Sharp
open Grid Bridge Intervals Repair Moves Classical Assemble Orbit Incidence Partition LocalShort Kernel
variable {n p q : ℕ} {r c : Margin n} {X Y A B C : Table n}

def Trail (R : Table n → Table n → Prop) (k : ℕ) (A B : Table n) :=
  ∃ (P : ℕ → Table n) (l : ℕ), P 0 = A ∧ P l = B ∧ l ≤ k ∧
    ∀ i < l, R (P i) (P (i+1))

variable {R : Table n → Table n → Prop}

private theorem Trail.nil (a : Table n) (k : ℕ) : Trail R k a a :=
  ⟨fun _ => a,0,rfl,rfl,Nat.zero_le _, fun _ h => by omega⟩

private theorem Trail.single (h : A = B ∨ R A B) : Trail R 1 A B := by
  rcases h with rfl|h
  · exact .nil _ _
  · refine ⟨fun i => if i = 0 then A else B,1,rfl,rfl,by omega,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h

private theorem Trail.mono (h : Trail R p A B) (hp : p ≤ q) : Trail R q A B := by
  obtain ⟨P,l,h0,hl,b,g⟩ := h
  exact ⟨P,l,h0,hl,b.trans hp,g⟩

private theorem Trail.trans (h : Trail R p A B) (g : Trail R q B C) :
    Trail R (p+q) A C := by
  obtain ⟨P,l,h0,hl,b,h⟩ := h
  obtain ⟨Q,m,g0,gm,d,g⟩ := g
  let f := fun i => if i < l then P i else Q (i-l)
  have left (i : ℕ) (hi : i ≤ l) : f i = P i := by
    rcases hi.lt_or_eq with hlo|rfl
    · simp [f,hlo]
    · simp [f,g0,hl]
  have right (i : ℕ) (hi : l ≤ i) : f i = Q (i-l) := by simp [f,hi.not_gt]
  refine ⟨f,l+m,(left 0 (by omega)).trans h0,?_,by omega,?_⟩
  · rw [right _ (by omega), Nat.add_sub_cancel_left,gm]
  intro i hi
  by_cases hlt : i < l
  · rw [left i hlt.le,left (i+1) hlt]
    exact h i hlt
  · rw [right i (by omega),right (i+1) (by omega),
        show i+1-l = i-l+1 by omega]
    exact g (i-l) (by omega)

private theorem lift_list {l : List (Table n)}
    (h : l.IsChain (Trail R 3)) (hs : l.head? = some A) (ht : l.getLast? = some B) :
    Trail R (3*(l.length-1)) A B := by
  induction l generalizing A with
  | nil => contradiction
  | cons x l ih =>
    simp at hs
    subst x
    cases l with
    | nil =>
      simp at ht
      subst B
      exact .nil _ _
    | cons y ys =>
      obtain ⟨h1,h2⟩ := List.isChain_cons_cons.mp h
      have g := ih h2 (show (y :: ys).head? = some y from rfl) (by simpa using ht)
      exact (h1.trans g).mono (by simp; omega)

variable {d : Arc n} {i j : ℕ} {w z : Corner} {t : Index r c}
  {D L F : List (Arc n)}

theorem corners {e : Edge} (h : Side i j e) : pos i j e.1 ∧ pos i j e.2 := by
  rcases h with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)|(rfl|rfl) <;> simp [pos]

theorem colsAt (h : Place d i j w) (g : pos i j z) (l m : Fin n) :
    Has (frame d i j w l m).2 (d.a z.1) ∧ Has (frame d i j w l m).2 (d.b z.2) := by
  constructor
  · by_cases he : z.1 = w.1
    · exact ⟨0,congrArg d.a he.symm⟩
    have ho : other i w.1 = z.1 := by
      have hx := h.xy.1
      have hz := g.1
      unfold other; split <;> omega
    exact ⟨1,congrArg d.a ho⟩
  · by_cases he : z.2 = w.2
    · exact ⟨2,congrArg d.b he.symm⟩
    have ho : other j w.2 = z.2 := by
      have hx := h.xy.2
      have hz := g.2
      unfold other; split <;> omega
    exact ⟨3,congrArg d.b ho⟩

theorem sqLocal (h : Place d i j w) (g : pos i j z) (l m : Fin n)
    (st : Circuit X Y A d.p d.q d.S d.T) :
    localTo (frame d i j w l m) (d.grid A w) (d.grid A z) := by
  let b := frame d i j w l m
  obtain ⟨ha,hb⟩ := colsAt (z:=(i,j)) h ⟨.inl rfl,.inl rfl⟩ l m
  obtain ⟨ha',hb'⟩ := colsAt (z:=(i+1,j+1)) h ⟨.inr rfl,.inr rfl⟩ l m
  have shift (M : Table n) (u a a' : Fin n) (hu : Has b.1 u) (h₁ : Has b.2 a)
      (h₂ : Has b.2 a') : localTo b M (move M u a a') := by
    intro x y ne
    by_cases eq : x = u
    · subst x
      refine ⟨hu,?_⟩
      by_cases yy : y = a
      · exact yy.symm ▸ h₁
      by_cases yy' : y = a'
      · exact yy'.symm ▸ h₂
      exact (ne (by simp [move,yy,yy'])).elim
    exact (ne (by simp [move,eq])).elim
  have base (v : Corner) (hv : pos i j v) : localTo b (d.grid A (i,j)) (d.grid A v) := by
    have hor : localTo b (d.grid A (i,j)) (d.grid A (i+1,j)) := by
      unfold Arc.grid
      rw [(st.horizontal i j h.hi h.hj.le).1]
      exact shift _ _ _ _ ⟨0,rfl⟩ ha ha'
    have ver (k : ℕ) (hk : k ≤ d.p) : localTo b (d.grid A (k,j)) (d.grid A (k,j+1)) := by
      unfold Arc.grid
      rw [(st.vertical k j hk h.hj).1]
      exact shift _ _ _ _ ⟨1,rfl⟩ hb' hb
    obtain ⟨x,y⟩ := v
    change (x=i ∨ x=i+1) ∧ (y=j ∨ y=j+1) at hv
    rcases hv with ⟨rfl|rfl,rfl|rfl⟩
    · exact Within.refl _ _ _
    · exact ver _ h.hi.le
    · exact hor
    exact Within.trans hor (ver _ h.hi)
  exact Within.trans (Within.sym (base w h.xy)) (base z g)

def Hit (t : Index r c) (U V : Table n) :=
  Exact r c U ∧ Exact r c V ∧ Legal U V ∧
    ∀ hu hv, ∃ a, Valid a (⟨U,hu⟩ : State r c) ⟨V,hv⟩ t

def Fixed (r c : Margin n) (d : Arc n) (A : Table n) (e : Edge) (l : Fin n) (B : Table n) :=
  Exact r c B ∧ ham B (d.grid A e.1) ≤ 2 ∧
    (d.a e.1.1 = d.b e.1.2 → B = d.grid A e.1) ∧
    ∀ s t, d.grid A e.1 s t ≠ B s t → s = l ∧ (t = d.a e.1.1 ∨ t = d.b e.1.2)

private theorem link {e f : Edge} {l m : Fin n} (o : Ordered t D) (eq : D = L ++ d :: F)
    (st : Circuit t.fst.1.val t.fst.2.val A d.p d.q d.S d.T)
    (ha : A = state t.fst.1.val L)
    (sr : Share d.p d.q e f) (raw : Raw r c (d.grid A e.2) (d.a e.2.1) (d.b e.2.2))
    (ord : c (d.a e.2.1) ≤ c (d.b e.2.2))
    (be : Fixed r c d A e l B) (cf : Fixed r c d A f m C) :
    Trail (Hit t) 3 B C := by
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
      Trail (Hit t) 1 I J := by
    apply Trail.single
    refine le.imp_right fun g => ⟨hI,hJ,g,?_⟩
    intro h₁ h₂
    subst A
    exact make o eq place raw ord (l:=l) (m:=m) (Within.trans (Within.sym wi) wj) (Within.sym wi)
  have u := Within.trans wb wu
  have v := Within.trans wb wv
  exact ((step be.1 hU wb u bu).trans (step hU hV u v uv)).trans (step hV cf.1 v wc vc)
private theorem one (o : Ordered t D) (eq : D = L ++ d :: F)
    (hA : Exact r c (state t.fst.1.val L)) :
    Exact r c (state t.fst.1.val (L ++ [d])) ∧
      Trail (Hit t) (3*(d.p*d.q)) (state t.fst.1.val L) (state t.fst.1.val (L ++ [d])) := by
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
  obtain ⟨list,hl,hs,ht,good,chain⟩ := two_sided_grid_path hd.hp hd.hq
    (fun i => c (d.a i)) (fun j => c (d.b j)) (congrArg c hd.hs) (congrArg c hd.ht) hd.ha hd.hb
  have get (e : Edge) : ∃ z : Fin n × Table n, e ∈ list → Fixed r c d A e z.1 z.2 := by
    by_cases h : e ∈ list
    · obtain ⟨he,plus,_⟩ := good e h
      obtain ⟨i,B,hB⟩ := localRepair (raw e.1 (bounds he).1) plus
      exact ⟨(i,B),fun _ => hB⟩
    · exact ⟨(d.a 0,A),fun g => (h g).elim⟩
  obtain ⟨P,hP⟩ := Classical.axiomOfChoice get
  let B := fun e => (P e).2
  have start : B entrance = A := (hP _ (List.mem_of_head? hs)).2.2.1 hd.hs
  have last : B (exitEdge d.p d.q) = state t.fst.1.val (L ++ [d]) :=
    ((hP _ (List.mem_of_getLast? ht)).2.2.1 hd.ht).trans finish
  have fin := (hP _ (List.mem_of_getLast? ht)).1
  change Exact r c (B _) at fin
  rw [last] at fin
  have seq : (list.map B).IsChain (Trail (Hit t) 3) := by
    apply (List.isChain_map B).mpr
    apply List.IsChain.imp_of_mem_imp _ chain
    intro e f he hf share
    exact link o eq st rfl share (raw _ (bounds (good e he).1).2) (good e he).2.2
      (hP e he) (hP f hf)
  have h₀ : (list.map B).head? = some A := by rw [List.head?_map,hs];exact congrArg some start
  have h₁ : (list.map B).getLast? = some (state t.fst.1.val (L++[d])) := by
    rw [List.getLast?_map,ht];exact congrArg some last
  exact ⟨fin,(lift_list seq h₀ h₁).mono (by simp only [List.length_map]; omega)⟩

theorem full (o : Ordered t D) :
    Trail (Hit t) (3*n^4/4) t.fst.1.val t.fst.2.val := by
  have go (F L : List (Arc n)) (eq : D = L ++ F) (hA : Exact r c (state t.fst.1.val L)) :
      Trail (Hit t) (3*(steps F)^2/4) (state t.fst.1.val L) t.fst.2.val := by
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
  have b := (o.plan.steps_le t.fst.1.property t.fst.2.property).trans
    (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  rw [← sq] at b
  have hh := Nat.pow_le_pow_left b 2
  rw [← pow_mul] at hh
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ hh)
end Q8.Sharp
