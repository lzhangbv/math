import DirectedKTV.VLBase
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Partition Assemble Bridge DirectedMix DirectedMix.Pairing Finset Sharp
open scoped Classical
variable {n : ℕ} {r c : Margin n} {a : Data n} {t s : Index r c}

theorem ValidNoLoc.support (ht : ValidNoLoc a t) : H t.fst = delta a.Z a.L := by
  rw [ht.comp,delta_comp]; rfl

private theorem via_opp {i j k l : Bool} (h : i ≠ j) (g : k ≠ l) (e : i ≠ k) :
    j ≠ l := by
  revert h g e
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem recoverNeg (ht : ValidNoLoc a t) (hs : ValidNoLoc a s)
    (hp : atCell t = atCell s) : t = s := by
  have hh := ht.support.trans hs.support.symm
  have hx : t.fst.1.val = s.fst.1.val := by
    let f : Cell n → Prop := fun x => t.fst.1.val x.1 x.2 ≠ s.fst.1.val x.1 x.2
    have mem (x : Cell n) (h : f x) : H t.fst x.1 x.2 = true := by
      by_contra hn
      have h' : H s.fst x.1 x.2 ≠ true := by rw [← hh]; exact hn
      have eq (u : Index r c) (hu : ValidNoLoc a u) (hn : H u.fst x.1 x.2 ≠ true) :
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
set_option maxRecDepth 3500 in
theorem two_load_neg (T : Finset (Index r c)) (z : Data n) (q : Box n)
    (hv : ∀ t ∈ T, ValidNoLoc z t) (pins : ∀ t ∈ T, Weighted.Pins t q) :
    ∑ t ∈ T, wt t * Weighted.mult t q ≤ 2 := by
  by_cases h : T.Nonempty
  · obtain ⟨t₀,ht₀⟩ := h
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
      apply recoverNeg (hv _ t.property) (hv _ s.property)
      funext v i
      by_cases h : bit B v i = true
      · exact congrArg Subtype.val (congrFun (congrFun hp v) ⟨i,h⟩)
      · have ht : bit (H t.val.fst) v i ≠ true := by rw [he t]; exact h
        have hs : bit (H s.val.fst) v i ≠ true := by rw [he s]; exact h
        simp only [atCell,dite_eq_right ht,dite_eq_right hs]
    let b := fun v (i : D B v) => z.good v i
    have hc : ∀ t v i, b v (p t v i) ≠ b v i := by
      intro t v i
      have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
      exact (hv _ t.property).opp v i h
    let v : Incidence.V n := .inl (q.1 0)
    let w : Incidence.V n := .inl (q.1 1)
    let s : ↥T := ⟨t₀,ht₀⟩
    let i : D B v := ⟨q.2 0,by rw [← he s]; exact (pins t₀ ht₀).ha⟩
    let x : D B w := ⟨q.2 2,by rw [← he s]; exact (pins t₀ ht₀).hb⟩
    have f (t : ↥T) : p t v i = p s v i :=
      Subtype.ext ((pins t.val t.property).first.trans (pins t₀ ht₀).first.symm)
    have g (t : ↥T) : p t w x = p s w x :=
      Subtype.ext ((pins t.val t.property).second.trans (pins t₀ ht₀).second.symm)
    let forget (u : Sigma (D B)) := (Sum.elim id id u.fst,u.snd.val)
    have hx : (⟨v,i⟩ : Sigma (D B)) ≠ ⟨w,x⟩ :=
      fun e => (pins t₀ ht₀).sep (congrArg forget e)
    have hy : (⟨v,i⟩ : Sigma (D B)) ≠ ⟨w,p s w x⟩ := by
      intro e
      apply (pins t₀ ht₀).sep'
      rw [← (pins t₀ ht₀).second]
      exact congrArg forget e
    have count := two_fixed_bound (D B) b p hi hc hd v w i (p s v i) x (p s w x) f g hx hy
    rw [Fintype.card_coe] at count
    have pos : (0:ℝ) < F (D B) := by
      have e := den_pos t₀
      unfold den at e
      rw [(hv t₀ ht₀).support] at e
      exact_mod_cast e
    let a := Fintype.card (D B v)/2
    let d := Fintype.card (D B w)/2
    calc
      _ = ∑ _t ∈ T, (a:ℝ) * (d:ℝ) / (F (D B):ℝ) := by
        apply sum_congr rfl
        intro t ht
        unfold wt den Weighted.mult Weighted.deg
        rw [(hv t ht).support,div_mul_eq_mul_div, one_mul]
      _ ≤ 2 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,div_le_iff₀ pos]
        exact_mod_cast count
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  norm_num

end Q8.Rev
