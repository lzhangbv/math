import DirectedKTV.FBase

/-! The separating path of Section 3. The circulation proof follows FGrid
and supplies the endpoint signs for the two oriented legs. -/
namespace Q8.Rev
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

private theorem grid_drop {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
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
      Changes (mark a b p) e → Changes (mark a b p) f → fix e u x → fix f v y → g x - g y ≤ w i j) :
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
        intro m y hmy
        have one := re _ _ hx
        have two := join _ hi _ hj _ _ _ _ _ _ he hy ec hc hx hmy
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

open Assemble Sharp Repair
variable {m : ℕ} {d : Arc m} {X Y : Table m}

private theorem nested {a b : ℕ → ℕ} {p x y u v : ℕ}
    (h : mark a b p (x,y)) (k : mark a b p (u,v)) :
    mark a b p (u,y) ∨ mark a b p (x,v) := by
  unfold mark at *
  simp only at *
  omega

private theorem right_pos {i x y : ℕ} (h : x=i ∨ x=i+1) (g : y=i ∨ y=i+1) :
    y=x ∨ y=other i x := by unfold other; split <;> omega

set_option maxHeartbeats 800000 in
private theorem span {a b : ℕ → ℕ} {p i j : ℕ} (g : Corner → ℝ)
    {h v : ℝ} (hp : 0 ≤ h) (vp : 0 ≤ v)
    (hor : ∀ w, pos i j w → mark a b p w → mark a b p (other i w.1,w.2) →
      ¬mark a b p (w.1,other j w.2) → |g w-g (other i w.1,w.2)| ≤ h)
    (ver : ∀ w, pos i j w → mark a b p w → mark a b p (w.1,other j w.2) →
      ¬mark a b p (other i w.1,w.2) → |g w-g (w.1,other j w.2)| ≤ v)
    {e f : Edge} (he : Side i j e) (hf : Side i j f)
    (ec : Changes (mark a b p) e) (fc : Changes (mark a b p) f) :
    g e.1 - g f.1 ≤ h+v := by
  obtain ⟨⟨x,y⟩,⟨l,k⟩⟩ := e
  obtain ⟨⟨u,w⟩,m⟩ := f
  have eq : (l,k)=(other i x,y) ∨ (l,k)=(x,other j y) := by
    simp only [Side,Between,Prod.mk.injEq] at he
    simp only [Prod.mk.injEq,other]
    split_ifs <;> omega
  have pe : pos i j (x,y) := (corners he).1
  have pf : pos i j (u,w) := (corners hf).1
  obtain ⟨p1,m1⟩ := ec
  obtain ⟨p2,_⟩ := fc
  change mark a b p (x,y) at p1
  change mark a b p (u,w) at p2
  change ¬mark a b p (l,k) at m1
  change g (x,y)-g (u,w) ≤ _
  have neg := eq.imp (fun q => q ▸ m1 : (l,k)=(other i x,y) → ¬mark a b p (other i x,y))
    (fun q => q ▸ m1 : (l,k)=(x,other j y) → ¬mark a b p (x,other j y))
  have hX : u = x ∨ u = other i x := right_pos pe.1 pf.1
  have hY : w = y ∨ w = other j y := right_pos pe.2 pf.2
  rcases hX with hX|hX <;> rcases hY with hY|hY <;> subst u w
  · linarith only [hp,vp]
  · have z := (abs_le.mp (ver _ pe p1 p2 (neg.resolve_right (not_not.mpr p2)))).2
    simp only at z; linarith only [z,hp]
  · have z := (abs_le.mp (hor _ pe p1 p2 (neg.resolve_left (not_not.mpr p2)))).2
    simp only at z; linarith only [z,vp]
  have nx : other i (other i x) = x := by
    have : x=i ∨ x=i+1 := pe.1; unfold other; split_ifs <;> omega
  have ny : other j (other j y) = y := by
    have : y=j ∨ y=j+1 := pe.2; unfold other; split_ifs <;> omega
  rcases neg with h1|h2
  · have mid := (nested p1 p2).resolve_left h1
    have f1 := (abs_le.mp (ver _ pe p1 mid h1)).2
    have f2 := hor _ pf p2
    simp only [nx,ny] at f2
    have f3 := (abs_le.mp (f2 mid h1)).1
    simp only at f1 f3; linarith only [f1,f3]
  have mid := (nested p1 p2).resolve_right h2
  have f1 := (abs_le.mp (hor _ pe p1 mid h2)).2
  have f2 := ver _ pf p2
  simp only [nx,ny] at f2
  have f3 := (abs_le.mp (f2 mid h2)).1
  simp only at f1 f3; linarith only [f1,f3]

theorem grid (c : Margin m) (hd : ValidArc X Y c d) (g : Corner → ℝ) (h v : ℕ → ℕ → ℝ)
    (hp : ∀ i j,0 ≤ h i j) (vp : ∀ i j,0 ≤ v i j)
    (hor : ∀ i j w, Place d i j w → c (d.b w.2) ≤ c (d.a w.1) →
      c (d.b w.2) ≤ c (d.a (other i w.1)) → c (d.a w.1) ≤ c (d.b (other j w.2)) →
      |g w-g (other i w.1,w.2)| ≤ h i j)
    (ver : ∀ i j w, Place d i j w → c (d.b w.2) ≤ c (d.a w.1) →
      c (d.b (other j w.2)) ≤ c (d.a w.1) → c (d.a (other i w.1)) ≤ c (d.b w.2) →
      |g w-g (w.1,other j w.2)| ≤ v i j) :
    g (0,0)-g (d.p,d.q) ≤ ∑ i ∈ range d.p, ∑ j ∈ range d.q,(h i j + v i j) := by
  let a := fun i => c (d.a i)
  let b := fun j => c (d.b j)
  have pos (w) (hw : mark a b d.p w) : b w.2 ≤ a w.1 := by
    rcases hw with lt | ⟨eq,_⟩
    · exact lt.le
    exact eq.le
  have neg (w) (hw : ¬mark a b d.p w) : a w.1 ≤ b w.2 :=
    le_of_not_gt fun h => hw (.inl h)
  refine grid_drop hd.hp hd.hq a b (congrArg c hd.hs) (congrArg c hd.ht) hd.ha hd.hb
    (fun e (_ : Unit) x => x=e.1) (fun e _ _ => ⟨(),_,rfl⟩)
    g _ _ (fun _ _ e => e) (fun _ _ e => e)
    (fun i j => h i j + v i j) (fun _ _ => add_nonneg (hp _ _) (vp _ _)) ?_
  intro i hi j hj e f _ _ x y he hf ec fc hx hy
  subst x y
  exact span g (hp _ _) (vp _ _)
    (fun w hs h1 h2 h3 => hor i j w ⟨hi,hj,hs⟩ (pos _ h1) (pos _ h2) (neg _ h3))
    (fun w hs h1 h2 h3 => ver i j w ⟨hi,hj,hs⟩ (pos _ h1) (pos _ h2) (neg _ h3))
    he hf ec fc

end Q8.Rev
