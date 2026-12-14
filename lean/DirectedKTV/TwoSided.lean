import DirectedKTV.Grid
/-! A local two-sided repair lemma, independent of any graph model. -/
namespace TwoSided
open Q8.Grid
variable {S : Type} {p q : ℕ} {A B C : S}
def Trail (R : S → S → Prop) (k : ℕ) (A B : S) :=
  ∃ (P : ℕ → S) (l : ℕ), P 0 = A ∧ P l = B ∧ l ≤ k ∧
    ∀ i < l, R (P i) (P (i+1))

variable {R : S → S → Prop}

theorem Trail.nil (a : S) (k : ℕ) : Trail R k a a :=
  ⟨fun _ => a,0,rfl,rfl,Nat.zero_le _, fun _ h => by omega⟩

theorem Trail.single (h : A = B ∨ R A B) : Trail R 1 A B := by
  rcases h with rfl|h
  · exact .nil _ _
  · refine ⟨fun i => if i = 0 then A else B,1,rfl,rfl,by omega,?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h

theorem Trail.mono (h : Trail R p A B) (hp : p ≤ q) : Trail R q A B := by
  obtain ⟨P,l,h0,hl,b,g⟩ := h
  exact ⟨P,l,h0,hl,b.trans hp,g⟩

theorem Trail.trans (h : Trail R p A B) (g : Trail R q B C) :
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

theorem lift_list {D : ℕ} {l : List S}
    (h : l.IsChain (Trail R D)) (hs : l.head? = some A) (ht : l.getLast? = some B) :
    Trail R (D*(l.length-1)) A B := by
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
      exact (h1.trans g).mono (by simp [Nat.mul_succ,Nat.add_comm])


/-- The repair witness can carry data used in a transition's record.
For a link the companion certificate is needed only at the first negative corner. -/
theorem cross {Aux : Type} {D : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℕ → ℕ) (hs : a 0 = b 0) (ht : a p = b q)
    (ha : ∀ i ≤ p, a 0 ≤ a i ∧ a i ≤ a p)
    (hb : ∀ j ≤ q, b 0 ≤ b j ∧ b j ≤ b q)
    (fix : Edge → Aux → S → Prop) (comp : Corner → Prop)
    (plus : ∀ e, IsEdge p q e → b e.1.2 ≤ a e.1.1 → ∃ u x, fix e u x)
    (minus : ∀ e, IsEdge p q e → a e.2.1 ≤ b e.2.2 → comp e.2)
    (first : ∀ u x, fix entrance u x → x = A)
    (last : ∀ u x, fix (exitEdge p q) u x → x = B)
    (join : ∀ e f u v x y, Share p q e f → comp e.2 → fix e u x → fix f v y →
      Trail R D x y) : Trail R (D*(p*q)) A B := by
  obtain ⟨l,hl,st,en,good,ch⟩ := two_sided_grid_path hp hq a b hs ht ha hb
  obtain ⟨i,hi,_⟩ := good _ (List.mem_of_head? st)
  obtain ⟨fallback,_⟩ := plus _ i hi
  have ex (e : Edge) : ∃ z : Aux × S, e ∈ l → fix e z.1 z.2 := by
    by_cases h : e ∈ l
    · obtain ⟨u,x,hx⟩ := plus e (good _ h).1 (good _ h).2.1
      exact ⟨(u,x),fun _ => hx⟩
    exact ⟨(fallback,A),fun h' => (h h').elim⟩
  choose v hv using ex
  let g := fun e => (v e).2
  have seq : (l.map g).IsChain (Trail R D) := by
    apply (List.isChain_map g).mpr
    apply List.IsChain.imp_of_mem_imp _ ch
    intro e f he hf sq
    exact join _ _ _ _ _ _ sq (minus e (good _ he).1 (good _ he).2.2) (hv _ he) (hv _ hf)
  have left : (l.map g).head? = some A := by
    rw [List.head?_map,st]
    exact congrArg some (first _ _ (hv _ (List.mem_of_head? st)))
  have right : (l.map g).getLast? = some B := by
    rw [List.getLast?_map,en]
    exact congrArg some (last _ _ (hv _ (List.mem_of_getLast? en)))
  exact (lift_list seq left right).mono (Nat.mul_le_mul_left D (by rw [List.length_map]; omega))
end TwoSided
