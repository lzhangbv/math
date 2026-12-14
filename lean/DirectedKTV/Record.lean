import DirectedKTV.OrbitBase
import DirectedKTV.Mask

/-!
# Seventeen cell symbols suffice

The actual record has no interval coordinates. At the least cell of every
component its toggle status is given by a single cutoff. Within a component
two competing initial colourings that share all mates agree everywhere once
they agree at one cell. Bad pairs require just one flipped incidence apiece.
-/
noncomputable section
namespace Q8.Coding
open Q8.Repair Q8.Kernel Q8.Incidence Q8.Orbit DirectedMix DirectedMix.Pairing Finset
variable {n : ℕ} {r c : Margin n}

structure Data (r c : Margin n) where
  W : State r c
  Z : Table n
  L : Table n
  flips : Finset (Cell n)
  cut : Fin (n^2+1)

def change (f : Finset (Cell n)) : V n → Fin n → Bool
  | .inl _, _ => false
  | .inr j, i => decide ((i,j) ∈ f)

def Data.good (a : Data r c) (v : V n) := corrected (bit a.Z v) (change a.flips v)

def Least (t : Index r c) (x : Cell n) :=
  ∀ y : Cell n, Reach t x y → Mask.cellId n x ≤ Mask.cellId n y

structure Valid (a : Data r c) (U : State r c) (t : Index r c) : Prop where
  comp : a.L = companion t.fst.1.val t.fst.2.val a.Z
  agree : Compatible t.fst.1.val t.fst.2.val a.Z
  maskZ : ham U.val a.Z ≤ 10
  maskL : ham a.W.val a.L ≤ 4
  small : a.flips.card ≤ 2
  opp : ∀ v i, bit (H t.fst) v i = true →
    a.good v (atCell t v i) ≠ a.good v i
  cutoff : ∀ x : Cell n, H t.fst x.1 x.2 = true → Least t x →
    (a.Z x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔ (Mask.cellId n x).val < a.cut.val)

abbrev Parts (M : ℕ) := (Fin 10 → Fin (M+1)) × (Fin 4 → Fin (M+1)) ×
    (Fin 2 → Fin (M+1)) × Fin (M+1)
def pack (M : ℕ) : Parts M ≃ (Fin 17 → Fin (M+1)) :=
  Fintype.equivOfCardEq (by
    simp only [Parts, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring)
def encode (U : State r c) (a : Data r c) : Code (State r c) (n^2) :=
  (a.W,pack (n^2) (Mask.enc 10 U.val a.Z,Mask.enc 4 a.W.val a.L,Mask.pad 2 a.flips,a.cut))

variable {a b : Data r c} {t s : Index r c} {U : State r c}

theorem decode (ht : Valid a U t) (hs : Valid b U s)
    (he : encode U a = encode U b) : a = b := by
  have hw := congrArg Prod.fst he
  have h := (pack (n^2)).injective (congrArg Prod.snd he)
  change a.W = b.W at hw
  simp only [Prod.mk.injEq] at h
  obtain ⟨hz,hl,hf,hc⟩ := h
  have hZ := Mask.decode hz ht.maskZ hs.maskZ
  have hL : a.L = b.L := by
    rw [← hw] at hl
    exact Mask.decode hl ht.maskL (hw.symm ▸ hs.maskL)
  have hF := Mask.pad_injective hf ht.small hs.small
  cases a
  cases b
  simp_all

theorem Valid.support (ht : Valid a U t) : H t.fst = delta a.Z a.L := by
  rw [ht.comp,delta_comp]; rfl

private theorem via_opp {i j k l : Bool} (h : i ≠ j) (g : k ≠ l) (e : i ≠ k) :
    j ≠ l := by
  revert h g e
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem recover (ht : Valid a U t) (hs : Valid a U s)
    (hp : atCell t = atCell s) : t = s := by
  have hh := ht.support.trans hs.support.symm
  have hx : t.fst.1.val = s.fst.1.val := by
    let f : Cell n → Prop := fun x => t.fst.1.val x.1 x.2 ≠ s.fst.1.val x.1 x.2
    have mem (x : Cell n) (h : f x) : H t.fst x.1 x.2 = true := by
      by_contra hn
      have h' : H s.fst x.1 x.2 ≠ true := by rw [← hh]; exact hn
      have eq (u : Index r c) (hu : Valid a U u) (hn : H u.fst x.1 x.2 ≠ true) :
          a.Z x.1 x.2 = u.fst.1.val x.1 x.2 := by
        apply hu.agree
        unfold H delta at hn
        revert hn
        cases u.fst.1.val x.1 x.2 <;> cases u.fst.2.val x.1 x.2 <;> decide
      exact h ((eq t ht hn).symm.trans (eq s hs h'))
    have closed (v : V n) (i : Fin n) (h : bit (H t.fst) v i = true)
        (he : bit t.fst.1.val v i ≠ bit s.fst.1.val v i) :
        bit t.fst.1.val v (atCell t v i) ≠ bit s.fst.1.val v (atCell t v i) := by
      have g := (atCell_opp s v i (hh ▸ h)).symm
      rw [← hp] at g
      exact via_opp (atCell_opp t v i h).symm g he
    have all (x y : Cell n) (h : Reach t x y) (h₀ : f x) : f y :=
      h f (fun z hz => closed (.inl z.1) z.2 (mem z hz) hz)
        (fun z hz => closed (.inr z.2) z.1 (mem z hz) hz) h₀
    classical
    funext i j
    by_contra ne
    let A := univ.filter f
    obtain ⟨x,hx,hmin⟩ := exists_min_image A (Mask.cellId n)
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    have hf := (mem_filter.mp hx).2
    have lt : Least t x := fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,all x y hy hf⟩)
    have ls : Least s x := by
      unfold Least Reach rm cm at lt ⊢
      rw [hp] at lt
      exact lt
    have e := (ht.cutoff x (mem x hf) lt).trans (hs.cutoff x (hh ▸ mem x hf) ls).symm
    unfold f at hf
    revert e hf
    cases a.Z x.1 x.2 <;> cases t.fst.1.val x.1 x.2 <;> cases s.fst.1.val x.1 x.2 <;> simp
  have hy : t.fst.2.val = s.fst.2.val := by
    unfold H at hh
    rw [hx] at hh
    exact delta_right hh
  exact index_inj (Prod.ext (Subtype.ext hx) (Subtype.ext hy)) hp
end Q8.Coding
