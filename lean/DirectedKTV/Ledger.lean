import DirectedKTV.Tint

/-! A record with an active cell and its original bit, with no stored cutoff. -/
noncomputable section
namespace Q8.Sharp
open Repair Kernel Incidence Orbit Partition Assemble Bridge DirectedMix DirectedMix.Pairing Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}
structure Data (n : ℕ) where
  b : Box n
  Z : Table n
  L : Table n
  red : Bool

def Data.good (a : Data n) := tint a.b a.Z

structure Valid (a : Data n) (U V : State r c) (t : Index r c) : Prop where
  cover : localTo a.b U.val V.val
  inside : localTo a.b U.val a.Z
  small : known a.b a.Z
  raw : Raw r c a.Z (a.b.2 0) (a.b.2 2)
  order : c (a.b.2 0) ≤ c (a.b.2 2)
  comp : a.L = companion t.fst.1.val t.fst.2.val a.Z
  agree : Compatible t.fst.1.val t.fst.2.val a.Z
  opp : ∀ v i, bit (H t.fst) v i = true →
    a.good v (atCell t v i) ≠ a.good v i
  anchor : t.fst.1.val (root a.b).1 (root a.b).2 = a.red
  active : ∃ (d : Arc n), (∀ y : Cell n, d.used y.1 y.2 ↔ Reach t (root a.b) y) ∧
    d.used (root a.b).1 (root a.b).2 ∧
    ∀ x : Cell n, H t.fst x.1 x.2 = true → Coding.Least t x → ¬d.used x.1 x.2 →
      (a.Z x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔ (Mask.cellId n x).val < key d)

variable {a : Data n} {t s : Index r c} {U V : State r c}
theorem make {D L F : List (Arc n)} {d : Arc n} {i j : ℕ} {w : Grid.Corner} {l m : Fin n}
    (h : Ordered t D) (eq : D = L ++ d :: F) (p : Place d i j w)
    (raw : Raw r c (d.grid (state t.fst.1.val L) w) (d.a w.1) (d.b w.2))
    (ord : c (d.a w.1) ≤ c (d.b w.2))
    (cov : localTo (frame d i j w l m) U.val V.val)
    (loc : localTo (frame d i j w l m) U.val (d.grid (state t.fst.1.val L) w)) :
    ∃ a, Valid a U V t := by
  let b := frame d i j w l m
  let Z := d.grid (state t.fst.1.val L) w
  refine ⟨⟨b,Z,companion t.fst.1.val t.fst.2.val Z,t.fst.1.val (root b).1 (root b).2⟩,
    cov,loc,p.entries l m h.plan eq,raw,ord,rfl,h.plan.prefix_compatible eq p.inside,
    opposite p h eq l m,rfl,d,h.component d (by simp [eq]) _ (p.used l m),p.used l m,?_⟩
  intro x hx least no
  have th := (h.threshold eq x hx least).1
  have off : ¬d.chosen w x.1 x.2 := fun g => no (Arc.chosen_used p.inside g)
  change d.grid (state t.fst.1.val L) w x.1 x.2 ≠ _ ↔ _
  rw [h.plan.prefix_bits eq p.inside,th]
  simp only [off,or_false]
  split <;> simp_all only [ne_eq,Bool.not_eq_self,not_false_eq_true,not_true_eq_false,iff_true,iff_false]

theorem Valid.support (ht : Valid a U V t) : H t.fst = delta a.Z a.L := by
  rw [ht.comp,delta_comp]; rfl

private theorem via_opp {i j k l : Bool} (h : i ≠ j) (g : k ≠ l) (e : i ≠ k) :
    j ≠ l := by
  revert h g e
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem recover (ht : Valid a U V t) (hs : Valid a U V s)
    (hp : atCell t = atCell s) : t = s := by
  have hh := ht.support.trans hs.support.symm
  have hx : t.fst.1.val = s.fst.1.val := by
    let f : Cell n → Prop := fun x => t.fst.1.val x.1 x.2 ≠ s.fst.1.val x.1 x.2
    have mem (x : Cell n) (h : f x) : H t.fst x.1 x.2 = true := by
      by_contra hn
      have h' : H s.fst x.1 x.2 ≠ true := by rw [← hh]; exact hn
      have eq (u : Index r c) (hu : Valid a U V u) (hn : H u.fst x.1 x.2 ≠ true) :
          a.Z x.1 x.2 = u.fst.1.val x.1 x.2 := by
        apply hu.agree
        unfold H delta at hn
        revert hn
        cases u.fst.1.val x.1 x.2 <;> cases u.fst.2.val x.1 x.2 <;> decide
      exact h ((eq t ht hn).symm.trans (eq s hs h'))
    have closed (v : Incidence.V n) (i : Fin n) (h : bit (H t.fst) v i = true)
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
    have lt : Coding.Least t x := fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,all x y hy hf⟩)
    have ls : Coding.Least s x := by
      unfold Coding.Least Reach rm cm at lt ⊢
      rw [hp] at lt
      exact lt
    obtain ⟨d,com,hd,cut⟩ := ht.active
    obtain ⟨d',com',hd',cut'⟩ := hs.active
    have same (z : Cell n) : d.used z.1 z.2 ↔ d'.used z.1 z.2 := by
      rw [com,com']
      unfold Reach rm cm
      rw [hp]
    have ek : key d = key d' := by
      obtain ⟨⟨u,hu,e⟩,_⟩ := key_spec (x:=root a.b) hd
      obtain ⟨⟨v,hv,g⟩,_⟩ := key_spec (x:=root a.b) hd'
      have h1 := (key_spec (x:=v) ((same v).mpr hv)).2
      have h2 := (key_spec (x:=u) ((same u).mp hu)).2
      omega
    have off : ¬d.used x.1 x.2 := by
      intro active
      exact all x (root a.b) ((com x).mp active).symm hf (ht.anchor.trans hs.anchor.symm)
    have e1 := cut x (mem x hf) lt off
    have e2 := cut' x (hh ▸ mem x hf) ls (fun g => off ((same x).mpr g))
    rw [ek] at e1
    have e := e1.trans e2.symm
    unfold f at hf
    revert e hf
    cases a.Z x.1 x.2 <;> cases t.fst.1.val x.1 x.2 <;> cases s.fst.1.val x.1 x.2 <;> simp
  have hy : t.fst.2.val = s.fst.2.val := by
    unfold H at hh
    rw [hx] at hh
    exact delta_right hh
  exact index_inj (Prod.ext (Subtype.ext hx) (Subtype.ext hy)) hp
theorem cancel (T : Finset (Index r c)) (z : Data n) (U V : State r c)
    (hv : ∀ t ∈ T, Valid z U V t) :
    T.card ≤ F (D (delta z.Z z.L)) ∧ ∀ t ∈ T, den t = F (D (delta z.Z z.L)) := by
  let B := delta z.Z z.L
  have he (t : ↥T) : H t.val.fst = B := (hv _ t.property).support
  have hm (t : ↥T) (v : Incidence.V n) (i : D B v) : bit B v (atCell t.val v i) = true := by
    have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
    exact (congrArg (fun X => bit X v (atCell t.val v i)) (he t).symm).trans
      (atCell_mem _ _ _ h)
  let p : ↥T → ∀ v, D B v → D B v := fun t v i => ⟨atCell t.val v i,hm t v i⟩
  have hi : ∀ t v, Function.Involutive (p t v) :=
    fun t v i => Subtype.ext (atCell_inv t.val v i)
  have hd : Function.Injective p := by
    intro t s hp
    apply Subtype.ext
    apply recover (hv _ t.property) (hv _ s.property)
    funext v i
    by_cases h : bit B v i = true
    · exact congrArg Subtype.val (congrFun (congrFun hp v) ⟨i,h⟩)
    · have ht : bit (H t.val.fst) v i ≠ true := by rw [he t]; exact h
      have hs : bit (H s.val.fst) v i ≠ true := by rw [he s]; exact h
      simp only [atCell,dite_eq_right ht,dite_eq_right hs]
  let b := fun v (i : D B v) => z.good v i
  let flip := fun v (_i : D B v) => false
  have hf : ∀ t v i, flip v (p t v i) ≠ flip v i ↔ b v (p t v i) = b v i := by
    intro t v i
    have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
    exact iff_of_false (not_not.mpr rfl) ((hv _ t.property).opp v i h)
  refine ⟨?_,?_⟩
  · rw [← Fintype.card_coe]
    exact fixed_record_bound (D B) b flip p hi hf hd
  · intro t ht
    unfold den
    rw [(hv _ ht).support]

end Q8.Sharp
