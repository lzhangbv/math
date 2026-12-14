import DirectedKTV.URecordMake
import DirectedKTV.ULiftCount

/-! An undirected record determines its two endpoints once the
uncolored local pairings are given. There is a single factorial product. -/
noncomputable section
namespace Undir.Record
open Q8 Q8.Repair Q8.Incidence Q8.Orbit Q8.Assemble Q8.Partition Q8.Sharp Finset
open scoped Classical
variable {n : ℕ} {d : Margin n}
variable {b : Box n} {R L : Table n} {red : Bool} {t s : Lift.Index d}

private theorem via_opp {i j k l : Bool} (h : i ≠ j) (g : k ≠ l) (e : i ≠ k) :
    j ≠ l := by
  revert h g e
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem recover (ht : Valid t b R L red) (hs : Valid s b R L red)
    (hp : atCell (Lift.full t) = atCell (Lift.full s)) : t = s := by
  have hh := ht.support.trans hs.support.symm
  have hx : t.fst.1.val = s.fst.1.val := by
    let f : Cell n → Prop := fun x => t.fst.1.val x.1 x.2 ≠ s.fst.1.val x.1 x.2
    have mem (x : Cell n) (h : f x) : H (Lift.full t).fst x.1 x.2 = true := by
      by_contra hn
      have h' : H (Lift.full s).fst x.1 x.2 ≠ true := by rw [← hh]; exact hn
      have eq (u : Lift.Index d) (hu : Valid u b R L red)
          (hn : H (Lift.full u).fst x.1 x.2 ≠ true) :
          R x.1 x.2 = u.fst.1.val x.1 x.2 := by
        apply hu.agree
        by_contra hne
        exact hn ((diff_iff (Lift.full u) _ _).mpr hne)
      exact h ((eq t ht hn).symm.trans (eq s hs h'))
    have closed (v : Incidence.V n) (i : Fin n) (h : bit (H (Lift.full t).fst) v i = true)
        (he : bit (Lift.full t).fst.1.val v i ≠ bit (Lift.full s).fst.1.val v i) :
        bit (Lift.full t).fst.1.val v (atCell (Lift.full t) v i) ≠
          bit (Lift.full s).fst.1.val v (atCell (Lift.full t) v i) := by
      have g := (atCell_opp (Lift.full s) v i (hh ▸ h)).symm
      rw [← hp] at g
      exact via_opp (atCell_opp (Lift.full t) v i h).symm g he
    have all (x y : Cell n) (h : Reach (Lift.full t) x y) (h₀ : f x) : f y :=
      h f (fun z hz => closed (.inl z.1) z.2 (mem z hz) hz)
        (fun z hz => closed (.inr z.2) z.1 (mem z hz) hz) h₀
    funext i j
    by_contra ne
    let A := univ.filter f
    obtain ⟨x,hx,hmin⟩ := exists_min_image A (Mask.cellId n)
      ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩⟩
    have hf := (mem_filter.mp hx).2
    have hf' : f x.swap := by
      change t.fst.1.val x.2 x.1 ≠ s.fst.1.val x.2 x.1
      rw [t.fst.1.property.sym x.2 x.1,s.fst.1.property.sym x.2 x.1]
      exact hf
    have lt : First t x :=
      ⟨fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,all x y hy hf⟩),
       fun y hy => hmin y (mem_filter.mpr ⟨mem_univ _,all x.swap y hy hf'⟩)⟩
    have ls : First s x := by
      unfold First Coding.Least Reach rm cm at lt ⊢
      rw [hp] at lt
      exact lt
    obtain ⟨a,com,hd,cut⟩ := ht.active
    obtain ⟨a',com',hd',cut'⟩ := hs.active
    have same (z : Cell n) : a.used z.1 z.2 ↔ a'.used z.1 z.2 := by
      rw [com,com']
      unfold Reach rm cm
      rw [hp]
    have ek : key a = key a' := by
      obtain ⟨⟨u,hu,e⟩,_⟩ := key_spec (x:=root b) hd
      obtain ⟨⟨v,hv,g⟩,_⟩ := key_spec (x:=root b) hd'
      have h1 := (key_spec (x:=v) ((same v).mpr hv)).2
      have h2 := (key_spec (x:=u) ((same u).mp hu)).2
      omega
    have off (y : Cell n) (hy : f y) : ¬a.used y.1 y.2 := by
      intro active
      exact all y (root b) ((com y).mp active).symm hy (ht.anchor.trans hs.anchor.symm)
    have e1 := cut x (mem x hf) lt (off x hf) (off x.swap hf')
    have e2 := cut' x (hh ▸ mem x hf) ls (mt (same x).mpr (off x hf))
      (mt (same x.swap).mpr (off x.swap hf'))
    rw [ek] at e1
    have e := e1.trans e2.symm
    unfold f at hf
    revert e hf
    cases R x.1 x.2 <;> cases t.fst.1.val x.1 x.2 <;> cases s.fst.1.val x.1 x.2 <;> simp
  have hy : t.fst.2.val = s.fst.2.val := by
    change delta t.fst.1.val t.fst.2.val = delta s.fst.1.val s.fst.2.val at hh
    rw [hx] at hh
    exact delta_right hh
  exact Lift.full_injective d (index_inj (Prod.ext (Subtype.ext hx) (Subtype.ext hy)) hp)

theorem unit_load (T : Finset (Lift.Index d)) (b : Box n) (R L : Table n) (red : Bool)
    (hv : ∀ t ∈ T, Valid t b R L red) : ∑ t ∈ T, Lift.wt t ≤ 1 := by
  apply Lift.fixed_record_bound T (delta R L) (colour b R)
    (fun t h => (hv t h).support) _ (fun t ht s hs => recover (hv t ht) (hv s hs))
  intro t ht v j hj
  rw [← (hv _ ht).support] at hj
  exact (hv _ ht).opp v j hj
end Undir.Record
