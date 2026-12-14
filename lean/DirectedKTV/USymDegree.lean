import DirectedKTV.USym
import DirectedKTV.UBox
/-! Projection of a single directed circuit from the paired double cover.
The projection flips an edge when either directed copy has been visited.
A visible circuit and its transpose are disjoint. -/
noncomputable section
namespace Undir
open Q8 Q8.Assemble Q8.Bridge Q8.Grid Q8.Sharp Finset
open Q8.Repair (Table Margin row col hit ham mismatch Compatible companion)
open scoped Classical
variable {n : ℕ} {d : Margin n} {X Y Z C : Table n} {a : Arc n}
  {D L F : List (Arc n)} {x y : Fin n}

theorem sym_eq (h : Graph X) : Sym X X = X := by
  funext i j; simp [Sym,h.sym j i]

theorem sym_finish (h : Graph Y) : Sym X Y = Y := by
  funext i j; simp [Sym,h.sym j i]

theorem sym_comp (h : Graph X) (g : Graph Y) (c : Compatible X Y Z) :
    Compatible X Y (Sym X Z) := by
  intro i j eq
  have he : X j i = Y j i := by rw [h.sym,g.sym,eq]
  simp [Sym,c i j eq,c j i he,h.sym j i]

theorem comp_raw (hx : Exact d X) (hy : Exact d Y)
    (hz : Raw d Z x y) (c : Compatible X Y Z) :
    Raw d (companion X Y Z) y x := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i; simp [companion,hx.diag,hy.diag,hz.diag]
  · intro i j; simp only [companion,hx.sym i j,hy.sym i j,hz.sym i j]
  intro j
  have hs : col Z j + col (companion X Y Z) j = col X j + col Y j := by
    unfold col
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => Repair.companion_cell c i j
  rw [hx.cols,hy.cols] at hs
  have := hz.cols j
  omega

theorem directed_cell (p : Plan X Y d D) (e : D = L ++ a :: F)
    {w : Corner} (hw : Inside a.p a.q w) {i j : Fin n}
    (ne : a.grid (state X L) w i j ≠ state X L i j) : a.used i j := by
  rw [p.prefix_bits e hw] at ne
  by_contra hn
  have off : ¬a.chosen w i j := fun h => hn (Arc.chosen_used hw h)
  simp [off,state] at ne

theorem skip_sym (p : Plan X Y d D) (e : D = L ++ a :: F)
    (hx : Graph X) (done : ∀ i j, a.used i j → covered L j i)
    {w : Corner} (hw : Inside a.p a.q w) :
    Sym X (a.grid (state X L) w) = Sym X (state X L) := by
  funext i j
  have test (u v : Fin n) (h : a.grid (state X L) w u v ≠ X u v) :
      state X L u v ≠ X u v ∨ state X L v u ≠ X v u := by
    by_cases he : state X L u v = X u v
    · have g := done _ _ (directed_cell p e hw (h ∘ (·.trans he)))
      exact .inr (by simp [state,g])
    exact .inl he
  have extend (u v : Fin n) (h : state X L u v ≠ X u v) :
      a.grid (state X L) w u v ≠ X u v := by
    by_cases h' : covered L u v
    · simp [p.prefix_bits e hw,h']
    exact (h (by simp [state,h'])).elim
  have iff : Sym X (a.grid (state X L) w) i j ≠ X i j ↔
      Sym X (state X L) i j ≠ X i j := by
    rw [sym_ne hx,sym_ne hx]
    exact ⟨fun h => h.elim (test i j) (fun k => (test j i k).symm),
      fun h => h.imp (extend i j) (extend j i)⟩
  revert iff
  generalize Sym X (a.grid (state X L) w) i j = b
  generalize Sym X (state X L) i j = c
  cases b <;> cases c <;> cases X i j <;> decide

theorem sym_raw (p : Plan X Y d D) (e : D = L ++ a :: F)
    (hx : Graph X) (hc : Repair.Exact d d (state X L))
    (hs : Exact d (Sym X (state X L)))
    (vis : ∀ i j, a.used i j → ¬covered L j i)
    (apart : ∀ i j, a.used i j → ¬a.used j i)
    {w : Corner} (hw : Inside a.p a.q w)
    (hz : Repair.Raw d d (a.grid (state X L) w) x y) :
    Raw d (Sym X (a.grid (state X L) w)) x y := by
  let Z := a.grid (state X L) w
  let C := state X L
  have ch (i j : Fin n) (h : Z i j ≠ C i j) :
      C i j = X i j ∧ C j i = X j i ∧ Z j i = X j i := by
    have u := directed_cell p e hw h
    have left := p.prefix_disjoint e u
    have right := vis i j u
    have no : ¬a.chosen w j i := fun f => apart i j u (Arc.chosen_used hw f)
    simp [C,Z,state,left,right,p.prefix_bits e hw,no]
  have point (i j : Fin n) :
      (Sym X Z i j).toNat + (C i j).toNat + (C j i).toNat =
      (Sym X C i j).toNat + (Z i j).toNat + (Z j i).toNat := by
    by_cases g : Z i j = C i j
    · by_cases k : Z j i = C j i
      · simp [Sym,g,k]
      obtain ⟨k₁,k₂,k₃⟩ := ch _ _ k
      simp only [Sym,g,k₁,k₂,ite_true,hx.sym j i]
      omega
    obtain ⟨g₁,g₂,g₃⟩ := ch _ _ g
    have ne : X i j ≠ Z i j := fun k => g (k.symm.trans g₁.symm)
    simp only [Sym,ite_eq_right ne,g₁,g₂,g₃,ite_true,hx.sym j i]
    omega
  refine ⟨⟨fun i => ?_,sym_apply hx⟩,fun j => ?_⟩
  · simp [Sym,hz.diag]
  have he := sum_congr (s₁:=univ) rfl fun i _ => point i j
  simp only [sum_add_distrib] at he
  change col (Sym X Z) j + col C j + row C j = col (Sym X C) j + col Z j + row Z j at he
  unfold C Z at he
  rw [hc.cols,hc.rows,hz.rows,hs.cols] at he
  have hh := hz.cols j
  omega
end Undir
