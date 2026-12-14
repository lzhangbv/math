import DirectedKTV.Intervals
import DirectedKTV.Short
import Mathlib.Data.List.Range

/-!
# Concatenate circuits with transition witnesses

Each witness identifies the active circuit and corner and hence its raw
matrix. We retain the two exact matrices and both Hamming mask bounds.
-/

namespace Q8.Assemble
open Grid Bridge Intervals Repair Moves Classical

variable {n p q : ℕ} {r c : Margin n} {X Y A B C : Table n}

def Path (R : Table n → Table n → Prop) (k : ℕ) (A B : Table n) :=
  ∃ (P : ℕ → Table n) (l : ℕ), P 0 = A ∧ P l = B ∧ l ≤ k ∧
    ∀ i < l, R (P i) (P (i+1))

variable {R : Table n → Table n → Prop}

private theorem Path.nil (a : Table n) (k : ℕ) : Path R k a a :=
  ⟨fun _ => a,0,rfl,rfl,Nat.zero_le _, fun _ h => by omega⟩

private theorem Path.single (h : A = B ∨ R A B) : Path R 1 A B := by
  rcases h with rfl|h
  · exact .nil _ _
  · refine ⟨fun i => if i = 0 then A else B,1,rfl,rfl,by omega,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h

private theorem Path.mono (h : Path R p A B) (hp : p ≤ q) : Path R q A B := by
  obtain ⟨P,l,h0,hl,b,g⟩ := h
  exact ⟨P,l,h0,hl,b.trans hp,g⟩

private theorem Path.trans (h : Path R p A B) (g : Path R q B C) :
    Path R (p+q) A C := by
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
    (h : l.IsChain (Path R 3)) (hs : l.head? = some A) (ht : l.getLast? = some B) :
    Path R (3*(l.length-1)) A B := by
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

structure Arc (n : ℕ) where
  p : ℕ
  q : ℕ
  a : ℕ → Fin n
  b : ℕ → Fin n
  u : ℕ → Fin n
  v : ℕ → Fin n

def Arc.S (d : Arc n) := fwd d.a d.u
def Arc.T (d : Arc n) := bwd d.b d.v
def Arc.k (d : Arc n) := d.p + d.q
def Arc.used (d : Arc n) (i j : Fin n) :=
  Uses d.S d.p i j ∨ Uses d.T d.q i j
def Arc.grid (d : Arc n) (A : Table n) : Corner → Table n := table A d.S d.T

structure ValidArc (X Y : Table n) (c : Margin n) (d : Arc n) : Prop where
  hp : 0 < d.p
  hq : 0 < d.q
  hs : d.a 0 = d.b 0
  ht : d.a d.p = d.b d.q
  ha : ∀ i ≤ d.p, c (d.a 0) ≤ c (d.a i) ∧ c (d.a i) ≤ c (d.a d.p)
  hb : ∀ j ≤ d.q, c (d.b 0) ≤ c (d.b j) ∧ c (d.b j) ≤ c (d.b d.q)
  steps : Circuit X Y X d.p d.q d.S d.T

def Separate (d e : Arc n) := ∀ i j, d.used i j → ¬e.used i j

def covered (D : List (Arc n)) (i j : Fin n) := ∃ d ∈ D, d.used i j

structure Plan (X Y : Table n) (c : Margin n) (D : List (Arc n)) : Prop where
  valid : ∀ d ∈ D, ValidArc X Y c d
  disjoint : D.Pairwise Separate
  cover : ∀ i j, X i j ≠ Y i j → covered D i j

noncomputable def state (X : Table n) (D : List (Arc n)) : Table n :=
  fun i j => if covered D i j then !(X i j) else X i j

variable {d : Arc n} {D L F : List (Arc n)}

theorem ValidArc.diff (h : ValidArc X Y c d) (i j : Fin n)
    (hu : d.used i j) : X i j ≠ Y i j := by
  have onStep (s : Step n) (hv : Valid X Y X s) (ht : s.touches i j) :
      X i j ≠ Y i j := by
    rcases ht with ⟨rfl,rfl|rfl⟩
    · exact hv.diff₁
    · exact hv.diff₂
  rcases hu with ⟨k,hk,ht⟩ | ⟨k,hk,ht⟩
  · exact onStep _ (h.steps.forward k hk) ht
  · exact onStep _ (h.steps.backward k hk) ht

theorem Plan.final (h : Plan X Y c D) : state X D = Y := by
  funext i j
  by_cases hu : covered D i j
  · have hd : X i j ≠ Y i j := by
      obtain ⟨d,hd,hg⟩ := hu
      exact (h.valid d hd).diff i j hg
    simp only [state,ite_eq_left hu]
    cases hx : X i j <;> cases hy : Y i j <;> simp_all
  · have he : X i j = Y i j := by_contra fun hn => hu (h.cover i j hn)
    simp [state,hu,he]

theorem Plan.active (h : Plan X Y c D) (eq : D = L ++ d :: F) :
    Circuit X Y (state X L) d.p d.q d.S d.T ∧
      d.grid (state X L) (d.p,d.q) = state X (L ++ [d]) := by
  have hd := (h.valid d (by simp [eq])).steps
  have sep (i j : Fin n) (hu : d.used i j) : ¬covered L i j := by
    rintro ⟨e,he,hg⟩
    have hp := h.disjoint
    rw [eq,List.pairwise_append] at hp
    exact hp.2.2 e he d (by simp) i j hg hu
  have same (s : Step n) (hv : Valid X Y X s)
      (hh : ∀ i j, s.touches i j → d.used i j) : Valid X Y (state X L) s := by
    refine ⟨hv.off,?_,?_,hv.diff₁,hv.diff₂⟩
    · simp [state,sep _ _ (hh _ _ ⟨rfl,.inl rfl⟩),hv.old]
    · simp [state,sep _ _ (hh _ _ ⟨rfl,.inr rfl⟩),hv.new]
  have step : Circuit X Y (state X L) d.p d.q d.S d.T :=
    ⟨fun k hk => same _ (hd.forward k hk) (fun _ _ ht => .inl ⟨k,hk,ht⟩),
     fun k hk => same _ (hd.backward k hk) (fun _ _ ht => .inr ⟨k,hk,ht⟩),
     hd.disjF,hd.disjB,hd.disjFB⟩
  refine ⟨step,?_⟩
  funext i j
  have hc : covered (L ++ [d]) i j ↔ covered L i j ∨ d.used i j := by
    simp [covered,or_and_right,exists_or]
  unfold Arc.grid
  rw [step.toggle _ ⟨le_rfl,le_rfl⟩]
  by_cases hu : d.used i j
  · have hn := sep _ _ hu
    unfold Arc.used at hc hu
    simp [state,hc,hu,hn]
  · unfold Arc.used at hc hu
    simp [state,hc,hu]

/-- Local connector property, with repeats allowed as padding. -/
def Connectors (r c : Margin n) :=
  ∀ {A B}, Exact r c A → Exact r c B → ham A B ≤ 8 →
    ∃ U V, Exact r c U ∧ Exact r c V ∧ (A = U ∨ Legal A U) ∧
      (U = V ∨ Legal U V) ∧ (V = B ∨ Legal V B) ∧ ham A U ≤ 8 ∧ ham A V ≤ 8

/-- Each transition carries the data of its original connector. -/
def Witness (r c : Margin n) (X Y : Table n) (D : List (Arc n)) (U V : Table n) :=
  Exact r c U ∧ Exact r c V ∧ Legal U V ∧
    ∃ L d F e B W, D = L ++ d :: F ∧ IsEdge d.p d.q e ∧
      Record r c X Y (d.grid (state X L)) e B W ∧
      ham U B ≤ 8 ∧ ham U (d.grid (state X L) e.1) ≤ 10

private theorem short_walk (conn : Connectors r c) (eq : D = L ++ d :: F)
    {e : Edge} (he : IsEdge d.p d.q e) {W : Table n}
    (recB : Record r c X Y (d.grid (state X L)) e B W)
    (hC : Exact r c C) (hd : ham B C ≤ 8) :
    Path (Witness r c X Y D) 3 B C := by
  obtain ⟨U,V,hU,hV,bu,uv,vc,du,dv⟩ := conn recB.state hC hd
  have step {I J : Table n} (hI : Exact r c I) (hJ : Exact r c J)
      (hi : ham B I ≤ 8) (legal : I = J ∨ Legal I J) :
      Path (Witness r c X Y D) 1 I J := by
    have hb : ham I B ≤ 8 := by rw [ham_symm]; exact hi
    exact .single (legal.imp_right fun le =>
      ⟨hI,hJ,le,L,d,F,e,B,W,eq,he,recB,hb,recB.connector I hb⟩)
  exact ((step recB.state hU (by simp) bu).trans (step hU hV du uv)).trans (step hV hC dv vc)

private theorem Plan.one (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y)
    (conn : Connectors r c) (eq : D = L ++ d :: F) (hA : Exact r c (state X L)) :
    Exact r c (state X (L ++ [d])) ∧
      Path (Witness r c X Y D) (3*(d.p*d.q)) (state X L) (state X (L ++ [d])) := by
  have hd := h.valid d (by simp [eq])
  have hc : Compatible X Y (state X L) := by
    intro i j hij
    have hn : ¬covered L i j := by
      rintro ⟨e,he,hg⟩
      exact (h.valid e (by simp [eq,he])).diff i j hg hij
    simp [state,hn]
  obtain ⟨step,finish⟩ := h.active eq
  have path : RepairedPath r c X Y d.p d.q (d.grid (state X L)) :=
    interval_path hd.hp hd.hq hX hY hA hc hd.hs hd.ht hd.ha hd.hb step
  obtain ⟨l,B,W,hl,_,ht,_,good,h0,hend,hchain⟩ := path
  rw [finish] at hend
  have heq : B (exitEdge d.p d.q) = state X (L ++ [d]) := by
    rw [List.getLast?_map,ht] at hend
    exact Option.some.inj hend
  have hex := (good _ (List.mem_of_getLast? ht)).2.state
  rw [heq] at hex
  have walk : (l.map B).IsChain (Path (Witness r c X Y D) 3) := by
    rw [List.isChain_map] at hchain ⊢
    apply List.IsChain.imp_of_mem_imp _ hchain
    intro e f he hf dist
    exact short_walk conn eq (good e he).1 (good e he).2 (good f hf).2.state dist
  exact ⟨hex, (lift_list walk h0 hend).mono (by simp only [List.length_map]; omega)⟩

def steps (D : List (Arc n)) := (D.map Arc.k).sum

theorem assemble (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y)
    (conn : Connectors r c) : Path (Witness r c X Y D) (3 * (steps D)^2) X Y := by
  have go (F L : List (Arc n)) (eq : D = L ++ F) (hA : Exact r c (state X L)) :
      Path (Witness r c X Y D) (3 * (steps F)^2) (state X L) Y := by
    induction F generalizing L with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      rw [h.final]
      exact .nil _ _
    | cons d F ih =>
      obtain ⟨hB,walk⟩ := h.one hX hY conn eq hA
      have next := ih (L ++ [d]) (by simpa using eq) hB
      apply (walk.trans next).mono
      have eqk : steps (d :: F) = d.p + d.q + steps F := by simp [steps,Arc.k]
      rw [eqk]
      simp only [pow_two,Nat.add_mul,Nat.mul_add]
      omega
  have hs : state X [] = X := by funext i j; simp [state,covered]
  have w := go D [] (by simp) (by rw [hs]; exact hX)
  rw [hs] at w
  exact w
end Q8.Assemble

namespace Q8.Assemble
open Grid Bridge Intervals Repair Moves Classical

variable {n p q : ℕ} {r c : Margin n} {X Y A B C : Table n}
variable {d : Arc n} {D L F : List (Arc n)}

/-- One distinct source cell per row step, on either arc. -/
private def cells (S : ℕ → Step n) (p : ℕ) :=
  (List.range p).map (fun i => ((S i).t,(S i).src))

private def srcs (d : Arc n) := cells d.S d.p ++ cells d.T d.q

private theorem cells_used {S : ℕ → Step n} {x : Fin n × Fin n}
    (h : x ∈ cells S p) : Uses S p x.1 x.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,rfl,.inl rfl⟩

private theorem srcs_used {x : Fin n × Fin n} (h : x ∈ srcs d) : d.used x.1 x.2 :=
  (List.mem_append.mp h).imp cells_used cells_used

private theorem cells_nodup {S : ℕ → Step n}
    (h : ∀ i < p, ∀ k < i, Apart (S i) (S k)) : (cells S p).Nodup := by
  rw [List.nodup_iff_pairwise_ne,cells,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro k i _ hi hk eq
  obtain ⟨er,ec⟩ := Prod.mk.inj eq
  exact h i (List.mem_range.mp hi) k hk _ _ ⟨rfl,.inl rfl⟩ ⟨er.symm,.inl ec.symm⟩

private theorem srcs_nodup (h : ValidArc X Y c d) : (srcs d).Nodup := by
  refine List.nodup_append.mpr
    ⟨cells_nodup h.steps.disjF,cells_nodup h.steps.disjB,?_⟩
  intro x hx y hy eq
  subst y
  obtain ⟨i,hi,ht⟩ := cells_used hx
  obtain ⟨j,hj,hu⟩ := cells_used hy
  exact h.steps.disjFB i hi j hj _ _ ht hu

/-- The source cells of all row steps inject into the off-diagonal host. -/
theorem Plan.steps_le (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y) :
    steps D ≤ n*(n-1) := by
  let l := D.flatMap srcs
  have nd : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine List.pairwise_flatMap.mpr
      ⟨fun d hd => srcs_nodup (h.valid d hd), h.disjoint.imp ?_⟩
    intro d e sep x hx y hy eq
    subst y
    exact sep _ _ (srcs_used hx) (srcs_used hy)
  have len : l.length = steps D := by
    simp only [l,List.length_flatMap,steps,srcs,cells,List.length_append,List.length_map,List.length_range]
    rfl
  have sub : l.toFinset ⊆ (Finset.univ : Finset (Fin n)).offDiag := by
    intro x hx
    obtain ⟨d,hd,hg⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    have diff := (h.valid d hd).diff _ _ (srcs_used hg)
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,?_⟩
    intro he
    rw [he,hX.diag,hY.diag] at diff
    contradiction
  have sz := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,len,Finset.offDiag_card] at sz
  simpa [Nat.mul_sub] using sz

theorem bounded_path (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y) :
    Path (Witness r c X Y D) (3*(n*(n-1))^2) X Y := by
  have w := assemble h hX hY (fun ha hb hd => Short.short_connector ha hb hd)
  exact w.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.steps_le hX hY) _))

end Q8.Assemble
