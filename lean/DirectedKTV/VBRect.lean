import DirectedKTV.VBBip

/-! Realise arbitrary bipartite margins on disjoint copies, with all the
isolates retained. Transport along fullEquiv does not change the clock. -/
noncomputable section
namespace Q8.Bip.Rectangle
open Repair Kernel Finset
open scoped Classical
variable {a b : ℕ} (r : Margin a) (c : Margin b)

def rows (b : ℕ) : Margin (a+b) := Fin.addCases (motive:=fun _ => ℕ) r (fun _ => 0)
def cols (a : ℕ) : Margin (a+b) := Fin.addCases (motive:=fun _ => ℕ) (fun _ => 0) c
def shores : Shores (rows r b) (cols c a) where
  U := univ.image (Fin.castAdd b)
  V := univ.image (Fin.natAdd a)
  disjoint := by
    rw [disjoint_left]
    intro x h g
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp g
    have h : a + j.val = i.val := congrArg Fin.val e
    omega
  out := by
    intro i
    induction i using Fin.addCases with
    | left u => intro _; exact mem_image.mpr ⟨u,mem_univ _,rfl⟩
    | right v => intro h; exact ((mem_filter.mp h).2 (by simp [rows])).elim
  inn := by
    intro i
    induction i using Fin.addCases with
    | left u => intro h; exact ((mem_filter.mp h).2 (by simp [cols])).elim
    | right v => intro _; exact mem_image.mpr ⟨v,mem_univ _,rfl⟩

@[simp] theorem u_card : (shores r c).U.card = a := by
  change (univ.image (Fin.castAdd b : Fin a → _)).card = a
  rw [card_image_of_injective _ (Fin.castAdd_injective _ _),card_univ,Fintype.card_fin]

@[simp] theorem v_card : (shores r c).V.card = b := by
  change (univ.image (Fin.natAdd a : Fin b → _)).card = b
  rw [card_image_of_injective _ (Fin.natAdd_injective _ _),card_univ,Fintype.card_fin]

@[simp] theorem size_eq : size (shores r c) = max a b := by simp [size]

abbrev Table := Fin a → Fin b → Bool
def prescribed (T : Table (a:=a) (b:=b)) : Prop :=
  (∀ i, (∑ j, (T i j).toNat) = r i) ∧ (∀ j, (∑ i, (T i j).toNat) = c j)
abbrev Fiber := {T : Table (a:=a) (b:=b) // prescribed r c T}

private def embed {m n : ℕ} (f : Fin m → Fin n) (h : Function.Injective f) :
    Fin m ≃ ↥(univ.image f) := Equiv.ofBijective
  (fun x => ⟨f x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩)
  ⟨fun _ _ e => h (congrArg Subtype.val e),by
    rintro ⟨y,hy⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact ⟨x,rfl⟩⟩
def eu : Fin a ≃ ↥(shores r c).U := embed (Fin.castAdd b) (Fin.castAdd_injective _ _)
def ev : Fin b ≃ ↥(shores r c).V := embed (Fin.natAdd a) (Fin.natAdd_injective _ _)

def restrict : RectTable (shores r c) ≃ Table (a:=a) (b:=b) where
  toFun T i j := T (eu r c i) (ev r c j)
  invFun T i j := T ((eu r c).symm i) ((ev r c).symm j)
  left_inv T := by funext i j; simp
  right_inv T := by funext i j; simp

theorem margins_iff (T : RectTable (shores r c)) :
    Margins (shores r c) T ↔ prescribed r c (restrict r c T) := by
  have hu (i) : rows r b (eu r c i) = r i := by
    change rows r b (Fin.castAdd b i) = _; simp [rows]
  have hv (j) : cols c a (ev r c j) = c j := by
    change cols c a (Fin.natAdd a j) = _; simp [cols]
  have rr (i) : (∑ j, ((restrict r c T) i j).toNat) =
      ∑ j, (T (eu r c i) j).toNat := (ev r c).sum_comp (fun j => (T (eu r c i) j).toNat)
  have cc (j) : (∑ i, ((restrict r c T) i j).toNat) =
      ∑ i, (T i (ev r c j)).toNat := (eu r c).sum_comp (fun i => (T i (ev r c j)).toNat)
  constructor
  · intro h
    exact ⟨fun i => (rr i).trans ((h.rows _).trans (hu i)),
      fun j => (cc j).trans ((h.cols _).trans (hv j))⟩
  intro h
  constructor
  · intro i
    obtain ⟨k,rfl⟩ := (eu r c).surjective i
    exact (rr k).symm.trans ((h.1 k).trans (hu k).symm)
  · intro j
    obtain ⟨k,rfl⟩ := (ev r c).surjective j
    exact (cc k).symm.trans ((h.2 k).trans (hv k).symm)

def fullEquiv : State (rows r b) (cols c a) ≃ Fiber r c :=
  (shoresEquiv (shores r c)).trans ((restrict r c).subtypeEquiv (margins_iff r c))

@[simp] theorem full_cell (X : State (rows r b) (cols c a)) (i : Fin a) (j : Fin b) :
    (fullEquiv r c X).val i j = X.val (Fin.castAdd b i) (Fin.natAdd a j) := rfl

theorem exact_rate {X Y : State (rows r b) (cols c a)} (h : Moves.Switch X.val Y.val) :
    (chain (shores r c)).P X Y = 1/(2*(a.choose 2:ℝ)*(b.choose 2:ℝ)) := by
  rw [switch_rate _ h,u_card,v_card]

end Q8.Bip.Rectangle
