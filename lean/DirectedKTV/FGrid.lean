import DirectedKTV.FBase

/-! A weighted variant of Grid.boundary_path. The circulation proof is
included locally because Grid.cut is private to its file. -/
namespace Q8.Weighted
open Grid Finset
noncomputable section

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

theorem grid_drop {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (a b : ℕ → ℕ) (hs : a 0 = b 0) (ht : a p = b q)
    (ha : ∀ i ≤ p, a 0 ≤ a i ∧ a i ≤ a p)
    (hb : ∀ j ≤ q, b 0 ≤ b j ∧ b j ≤ b q)
    {Aux S : Type} (fix : Edge → Aux → S → Prop)
    (plus : ∀ e, IsEdge p q e → b e.1.2 ≤ a e.1.1 → ∃ u x, fix e u x)
    (g : S → ℝ) (A B : S)
    (first : ∀ u x, fix entrance u x → x = A)
    (last : ∀ u x, fix (exitEdge p q) u x → x = B)
    (w : ℕ → ℕ → ℝ) (wn : ∀ i j, 0 ≤ w i j)
    (join : ∀ i, i < p → ∀ j, j < q → ∀ e f u v x y, Side i j e → Side i j f →
      a e.2.1 ≤ b e.2.2 → fix e u x → fix f v y → g x - g y ≤ w i j) :
    g A - g B ≤ ∑ i ∈ range p, ∑ j ∈ range q, w i j := by
  classical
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
  let box := (range p) ×ˢ (range q)
  let W := fun x : Corner => w x.1 x.2
  let R := fun (T : Finset Corner) (e : Edge) =>
    ∀ u x, fix e u x → g A - g x ≤ ∑ z ∈ T, W z
  have starts (T) : R T entrance := by
    intro u x hx
    rw [first _ _ hx, sub_self]
    exact sum_nonneg fun z _ => wn _ _
  have expand {T U : Finset Corner} (h : T ⊆ U) (e) (hr : R T e) : R U e :=
    fun u x hx => (hr u x hx).trans (sum_le_sum_of_subset_of_nonneg h fun z _ _ => wn _ _)
  have go (k : ℕ) (T : Finset Corner) (sub : T ⊆ box)
      (done : ∀ i j, (i,j) ∈ T → ∀ f, Side i j f → Changes (mark a b p) f → R T f)
      (num : box.card ≤ k + T.card) : R box (exitEdge p q) := by
    induction k using Nat.strong_induction_on generalizing T with
    | h k ih =>
      by_cases stop : R T (exitEdge p q)
      · exact expand sub _ stop
      obtain ⟨i,hi,j,hj,e,he,ec,re,f,hf,fc,nf⟩ := cut hq bd (R T) (starts T) stop
      have fresh : (i,j) ∉ T := fun hin => nf (done i j hin f hf fc)
      have ins : insert (i,j) T ⊆ box :=
        insert_subset (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩) sub
      have nu := card_le_card ins
      rw [card_insert_of_notMem fresh] at nu
      apply ih (k-1) (by omega) _ ins _ (by rw [card_insert_of_notMem fresh]; omega)
      intro u v huv h hy hc
      rcases mem_insert.mp huv with heq | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        have pos : b e.1.2 ≤ a e.1.1 := by
          rcases ec.1 with lt | ⟨eq,_⟩
          · exact lt.le
          · exact eq.le
        obtain ⟨l,x,hx⟩ := plus _ (side_isEdge hi hj he) pos
        have be : a e.2.1 ≤ b e.2.2 := le_of_not_gt (fun h => ec.2 (.inl h))
        intro m y hmy
        have one := re _ _ hx
        have two := join _ hi _ hj _ _ _ _ _ _ he hy be hx hmy
        rw [sum_insert fresh]
        change _ ≤ w _ _ + _
        linarith only [one,two]
      · exact expand (subset_insert _ _) _ (done _ _ old _ hy hc)
  have ok := go box.card ∅ (empty_subset _) (by simp) (by simp)
  have ef : IsEdge p q (exitEdge p q) := by
    refine .inl ⟨p-1,by omega,q,le_rfl,.inr ?_⟩
    simp [exitEdge, Nat.sub_add_cancel hp]
  obtain ⟨u,x,hx⟩ := plus _ ef (by simp [exitEdge,ht])
  have ans := ok _ _ hx
  rw [last _ _ hx] at ans
  simpa only [box,W,sum_product] using ans
end
end Q8.Weighted
