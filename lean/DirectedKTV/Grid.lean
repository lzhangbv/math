import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card

/-!
# Two-sided grid path

The grid is a rectangle of unit squares. Each edge is written with its
designated plus endpoint first. A discrete circulation argument forces a
square across any cut separating the entrance from the exit. We add such
squares one at a time. This proves the stronger bound `p*q + 1` on list length.
-/

namespace Q8.Grid

abbrev Corner := ℕ × ℕ
abbrev Edge := Corner × Corner

def Between (x y : Corner) (e : Edge) : Prop := e = (x,y) ∨ e = (y,x)

/-- All sides of a unit square, allowing either orientation. -/
def Side (i j : ℕ) (e : Edge) : Prop :=
  Between (i,j) (i+1,j) e ∨ Between (i,j+1) (i+1,j+1) e ∨
  Between (i,j) (i,j+1) e ∨ Between (i+1,j) (i+1,j+1) e

def IsEdge (p q : ℕ) (e : Edge) : Prop :=
  (∃ i < p, ∃ j ≤ q, Between (i,j) (i+1,j) e) ∨
  (∃ i ≤ p, ∃ j < q, Between (i,j) (i,j+1) e)

def Share (p q : ℕ) (e f : Edge) : Prop :=
  ∃ i < p, ∃ j < q, Side i j e ∧ Side i j f

def Changes (c : Corner → Prop) (e : Edge) : Prop := c e.1 ∧ ¬c e.2

def entrance : Edge := ((0,0),(0,1))
def exitEdge (p q : ℕ) : Edge := ((p,q),(p-1,q))

structure Boundary (c : Corner → Prop) (p q : ℕ) : Prop where
  bottom : ∀ i ≤ p, c (i,0)
  right : ∀ j ≤ q, c (p,j)
  left : ∀ j ≤ q, 0 < j → ¬c (0,j)
  top : ∀ i < p, ¬c (i,q)

private theorem side_isEdge {p q i j : ℕ} {e : Edge}
    (hi : i < p) (hj : j < q) (h : Side i j e) : IsEdge p q e := by
  rcases h with hb | ht | hl | hr
  · exact .inl ⟨i, hi, j, hj.le, hb⟩
  · exact .inl ⟨i, hi, j+1, hj, ht⟩
  · exact .inr ⟨i, hi.le, j, hj, hl⟩
  · exact .inr ⟨i+1, hi, j, hj, hr⟩

section Circulation

open Classical

private noncomputable def bit (c : Corner → Prop) (x : Corner) : ℤ :=
  if c x then 1 else 0

/-- Signed colour difference on the designated side of a cut, zero elsewhere. -/
private noncomputable def flux (c : Corner → Prop) (R : Edge → Prop)
    (x y : Corner) : ℤ :=
  if R (if c x then (x,y) else (y,x)) then bit c y - bit c x else 0

private theorem flux_eq (c : Corner → Prop) (R : Edge → Prop) (x y : Corner)
    (h : ∀ e, Between x y e → Changes c e → R e) :
    flux c R x y = bit c y - bit c x := by
  by_cases hx : c x <;> by_cases hy : c y
  · simp [flux, bit, hx, hy]
  · simp [flux, hx, h (x,y) (.inl rfl) ⟨hx,hy⟩]
  · simp [flux, hx, h (y,x) (.inr rfl) ⟨hy,hx⟩]
  · simp [flux, bit, hx, hy]

private theorem flux_zero (c : Corner → Prop) (R : Edge → Prop) (x y : Corner)
    (h : ∀ e, Between x y e → Changes c e → ¬R e) :
    flux c R x y = 0 := by
  by_cases hx : c x <;> by_cases hy : c y
  · simp [flux, bit, hx, hy]
  · simp [flux, hx, h (x,y) (.inl rfl) ⟨hx,hy⟩]
  · simp [flux, hx, h (y,x) (.inr rfl) ⟨hy,hx⟩]
  · simp [flux, bit, hx, hy]

private def H (F : Corner → Corner → ℤ) (i j : ℕ) := F (i,j) (i+1,j)
private def V (F : Corner → Corner → ℤ) (i j : ℕ) := F (i,j) (i,j+1)

/-- If no square straddles the cut, its four fluxes sum to zero with signs. -/
private theorem square (c : Corner → Prop) (R : Edge → Prop) (i j : ℕ)
    (closed : ∀ e, Side i j e → Changes c e → R e →
      ∀ f, Side i j f → Changes c f → R f) :
    H (flux c R) i j + V (flux c R) (i+1) j =
      H (flux c R) i (j+1) + V (flux c R) i j := by
  unfold H V
  by_cases hex : ∃ e, Side i j e ∧ Changes c e ∧ R e
  · obtain ⟨e, he, hc, hr⟩ := hex
    have h := closed e he hc hr
    rw [flux_eq c R (i,j) (i+1,j) (fun f hf => h f (.inl hf)),
        flux_eq c R (i+1,j) (i+1,j+1) (fun f hf => h f (.inr (.inr (.inr hf)))),
        flux_eq c R (i,j+1) (i+1,j+1) (fun f hf => h f (.inr (.inl hf))),
        flux_eq c R (i,j) (i,j+1) (fun f hf => h f (.inr (.inr (.inl hf))))]
    omega
  · have h : ∀ f, Side i j f → Changes c f → ¬R f :=
      fun f hf hc hr => hex ⟨f, hf, hc, hr⟩
    rw [flux_zero c R (i,j) (i+1,j) (fun f hf => h f (.inl hf)),
        flux_zero c R (i+1,j) (i+1,j+1) (fun f hf => h f (.inr (.inr (.inr hf)))),
        flux_zero c R (i,j+1) (i+1,j+1) (fun f hf => h f (.inr (.inl hf))),
        flux_zero c R (i,j) (i,j+1) (fun f hf => h f (.inr (.inr (.inl hf))))]

private def row (F : Corner → Corner → ℤ) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => row F j i + H F i j

private theorem row_zero (F : Corner → Corner → ℤ) (p j : ℕ)
    (h : ∀ i < p, H F i j = 0) : row F j p = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [row, h p (by omega), ih (fun i hi => h i (by omega))]
    rfl

private theorem strip (F : Corner → Corner → ℤ) (p j : ℕ)
    (h : ∀ i < p, H F i j + V F (i+1) j = H F i (j+1) + V F i j) :
    row F j p + V F p j = row F (j+1) p + V F 0 j := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hp := h p (by omega)
    simp only [row]
    omega

/-- Every cut separating the two boundary edges has a straddling square.
A closed cut would have zero circulation everywhere, but the entrance
alone contributes -1 on the vertical boundary. -/
private theorem cut {p q : ℕ} {c : Corner → Prop}
    (hq : 0 < q) (h : Boundary c p q) (R : Edge → Prop)
    (start : R entrance) (stop : ¬R (exitEdge p q)) :
    ∃ i < p, ∃ j < q, ∃ e, Side i j e ∧ Changes c e ∧ R e ∧
      ∃ f, Side i j f ∧ Changes c f ∧ ¬R f := by
  by_contra hn
  let F := flux c R
  have hc : ∀ j < q, row F j p + V F p j = row F (j+1) p + V F 0 j := by
    intro j hj
    apply strip
    intro i hi
    apply square
    intro e he hce hre f hf hcf
    by_contra hrf
    exact hn ⟨i,hi,j,hj,e,he,hce,hre,f,hf,hcf,hrf⟩
  have hb : row F 0 p = 0 := by
    apply row_zero
    intro i hi
    simp [H, F, flux, bit, h.bottom i hi.le, h.bottom (i+1) hi]
  have ht : row F q p = 0 := by
    apply row_zero
    intro i hi
    by_cases he : i+1 = p
    · have hs : ¬R ((i+1,q),(i,q)) := by
        have he' : i = p-1 := by omega
        rw [he, he']
        exact stop
      simp [H, F, flux, h.top i hi, hs]
    · simp [H, F, flux, bit, h.top i hi, h.top (i+1) (by omega)]
  have hr : ∀ j < q, V F p j = 0 := by
    intro j hj
    simp [V, F, flux, bit, h.right j hj.le, h.right (j+1) hj]
  have hl : ∀ j < q, 0 < j → V F 0 j = 0 := by
    intro j hj hpos
    simp [V, F, flux, bit, h.left j hj.le hpos, h.left (j+1) hj (by omega)]
  have he : V F 0 0 = -1 := by
    unfold entrance at start
    simp [V, F, flux, bit, h.bottom 0 (by omega), h.left 1 hq (by omega), start]
  have one : ∀ j ≤ q, 0 < j → row F j p = 1 := by
    intro j
    induction j with
    | zero => intro _ hj; omega
    | succ j ih =>
      intro hj _
      have hs := hc j hj
      rw [hr j hj] at hs
      by_cases hz : j = 0
      · subst j
        omega
      · have hp : 0 < j := by omega
        have hl' := hl j hj hp
        have prev := ih (by omega) hp
        omega
  have ht' := one q (by omega) hq
  omega

end Circulation

/-- A list with at most `n` transitions, from the entrance to `f`. -/
def Reach (c : Corner → Prop) (p q n : ℕ) (f : Edge) : Prop :=
  ∃ l : List Edge, l.length ≤ n + 1 ∧ l.head? = some entrance ∧
    l.getLast? = some f ∧ (∀ e ∈ l, IsEdge p q e ∧ Changes c e) ∧
    l.IsChain (Share p q)

private theorem Reach.mono {c : Corner → Prop} {p q n m : ℕ} {f : Edge}
    (h : Reach c p q n f) (hn : n ≤ m) : Reach c p q m f := by
  obtain ⟨l,hl,hs,ht,hg,hc⟩ := h
  exact ⟨l, by omega, hs, ht, hg, hc⟩

private theorem Reach.step {c : Corner → Prop} {p q n : ℕ} {e f : Edge}
    (h : Reach c p q n e) (hsq : Share p q e f) (hcf : Changes c f) :
    Reach c p q (n+1) f := by
  obtain ⟨l,hl,hs,ht,hg,hc⟩ := h
  have hne : l ≠ [] := by intro hnil; simp [hnil] at hs
  refine ⟨l ++ [f], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [List.head?_append_of_ne_nil l hne, hs]
  · rw [List.getLast?_append_of_ne_nil l (by simp)]
    rfl
  · intro x hx
    rcases List.mem_append.mp hx with hxl | hxf
    · exact hg x hxl
    · obtain rfl := List.mem_singleton.mp hxf
      obtain ⟨i,hi,j,hj,_,hx⟩ := hsq
      exact ⟨side_isEdge hi hj hx, hcf⟩
  · apply hc.append (.singleton f)
    simpa [ht] using hsq

/-- At most one transition per square is needed. A processed square has
all its changing edges reachable within the current budget. -/
theorem boundary_path {p q : ℕ} {c : Corner → Prop} (hq : 0 < q)
    (h : Boundary c p q) : Reach c p q (p*q) (exitEdge p q) := by
  let box := (Finset.range p).product (Finset.range q)
  have size : box.card = p*q := by simp [box]
  have start (n : ℕ) : Reach c p q n entrance := by
    refine ⟨[entrance], by simp, rfl, rfl, ?_, .singleton _⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨.inr ⟨0, Nat.zero_le p, 0, hq, .inl rfl⟩,
      h.bottom 0 (Nat.zero_le p), h.left 1 hq (by omega)⟩
  let processed := fun (S : Finset Corner) =>
    ∀ i j, (i,j) ∈ S → ∀ f, Side i j f → Changes c f → Reach c p q S.card f
  have advance (S : Finset Corner) (sub : S ⊆ box) (done : processed S)
      (stop : ¬Reach c p q S.card (exitEdge p q)) :
      ∃ T : Finset Corner, T ⊆ box ∧ T.card = S.card + 1 ∧ processed T := by
    obtain ⟨i,hi,j,hj,e,he,_,hre,f,hf,hcf,hnf⟩ :=
      cut hq h (Reach c p q S.card) (start S.card) stop
    have fresh : (i,j) ∉ S := fun hin => hnf (done i j hin f hf hcf)
    have ins : insert (i,j) S ⊆ box :=
      Finset.insert_subset
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩) sub
    have card := Finset.card_insert_of_notMem fresh
    refine ⟨insert (i,j) S, ins, card, ?_⟩
    intro u v huv x hx hcx
    rw [card]
    rcases Finset.mem_insert.mp huv with heq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      exact hre.step ⟨_,hi,_,hj,he,hx⟩ hcx
    · exact (done u v old x hx hcx).mono (by omega)
  have go (k : ℕ) (S : Finset Corner) (sub : S ⊆ box) (done : processed S)
      (budget : p*q ≤ k + S.card) : Reach c p q (p*q) (exitEdge p q) := by
    induction k generalizing S with
    | zero =>
      by_cases stop : Reach c p q S.card (exitEdge p q)
      · exact stop.mono (size ▸ Finset.card_le_card sub)
      obtain ⟨T, hT, hcard, _⟩ := advance S sub done stop
      have lim := Finset.card_le_card hT
      omega
    | succ k ih =>
      by_cases stop : Reach c p q S.card (exitEdge p q)
      · exact stop.mono (size ▸ Finset.card_le_card sub)
      obtain ⟨T, hT, hcard, hdone⟩ := advance S sub done stop
      exact ih T hT hdone (by omega)
  exact go (p*q) ∅ (Finset.empty_subset _) (by simp [processed]) (by simp)

section Heights

variable {α : Type*} [LinearOrder α]

/-- Use the plus sign on tied corners of the bottom and right sides. -/
def mark (a b : ℕ → α) (p : ℕ) (x : Corner) : Prop :=
  b x.2 < a x.1 ∨ (b x.2 = a x.1 ∧ (x.2 = 0 ∨ x.1 = p))

/-- The two sequences are the heights along the two arcs. Only their
restrictions to `0..p` and `0..q` are used, with repeated heights allowed. -/
theorem two_sided_grid_path {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℕ → α) (hs : a 0 = b 0) (ht : a p = b q)
    (ha : ∀ i ≤ p, a 0 ≤ a i ∧ a i ≤ a p)
    (hb : ∀ j ≤ q, b 0 ≤ b j ∧ b j ≤ b q) :
    ∃ l : List Edge, l.length ≤ p*q + 1 ∧ l.head? = some entrance ∧
      l.getLast? = some (exitEdge p q) ∧
      (∀ e ∈ l, IsEdge p q e ∧ b e.1.2 ≤ a e.1.1 ∧ a e.2.1 ≤ b e.2.2) ∧
      l.IsChain (Share p q) := by
  have bd : Boundary (mark a b p) p q := by
    constructor
    · intro i hi
      have hx : b 0 ≤ a i := hs ▸ (ha i hi).1
      exact hx.lt_or_eq.imp_right (fun he => ⟨he, .inl rfl⟩)
    · intro j hj
      have hx : b j ≤ a p := ht.symm ▸ (hb j hj).2
      exact hx.lt_or_eq.imp_right (fun he => ⟨he, .inr rfl⟩)
    · intro j hj hj0 hm
      have hx : a 0 ≤ b j := hs.symm ▸ (hb j hj).1
      rcases hm with hlt | ⟨_, h0 | h0⟩
      · exact hx.not_gt hlt
      · exact hj0.ne' h0
      · exact hp.ne h0
    · intro i hi hm
      have hx : a i ≤ b q := ht ▸ (ha i hi.le).2
      rcases hm with hlt | ⟨_, h0 | h0⟩
      · exact hx.not_gt hlt
      · exact hq.ne' h0
      · exact hi.ne h0
  obtain ⟨l,hl,hstart,hend,hgood,hchain⟩ := boundary_path hq bd
  refine ⟨l,hl,hstart,hend,?_,hchain⟩
  intro e he
  obtain ⟨hgrid,hplus,hminus⟩ := hgood e he
  refine ⟨hgrid, ?_, le_of_not_gt (fun hlt => hminus (.inl hlt))⟩
  rcases hplus with hlt | ⟨heq,_⟩
  · exact hlt.le
  · exact heq.le

end Heights

end Q8.Grid
