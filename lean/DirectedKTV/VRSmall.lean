import DirectedKTV.VLBase

/-! Lemma 4.1, the case in which at most five labels occur.
A triangle displays all three labels on both shores. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel LocalShort Finset Moves
open scoped Classical
variable {m : ℕ} {r c : Margin m} {A B : State r c} {a : Key m}

def Joined (a : Key m) (A B : State r c) :=
  short6 a A B ∨ ∃ E : State r c, (A=E ∨ short4 a A E) ∧ (E=B ∨ short4 a E B)

theorem four_shown (h : Switch A.val B.val) : 4 ≤ (display A B).card := by
  obtain ⟨i,j,x,y,a,b,c,d,e,f,g,h,_⟩ := h
  have ij : i ≠ j := by rintro rfl; simp_all
  have xy : x ≠ y := by rintro rfl; simp_all
  have ix : i ≠ x := by rintro rfl; simp [A.property.diag] at a
  have iy : i ≠ y := by rintro rfl; simp [B.property.diag] at f
  have jx : j ≠ x := by rintro rfl; simp [B.property.diag] at h
  have jy : j ≠ y := by rintro rfl; simp [A.property.diag] at c
  have sub : ({i,j,x,y} : Finset _) ⊆ display A B := by
    have h1 : A.val i x ≠ B.val i x := by simp [a,e]
    have h2 : A.val j y ≠ B.val j y := by simp [c,g]
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    simp only [display,Force.rows,Force.cols,mem_union,mem_filter,mem_univ,true_and]
    rcases hk with rfl|rfl|rfl|rfl
    · exact .inl ⟨x,h1⟩
    · exact .inl ⟨y,h2⟩
    · exact .inr ⟨i,h1⟩
    · exact .inr ⟨j,h2⟩
  exact le_trans (by simp [ij,ix,iy,jx,jy,xy]) (card_le_card sub)

theorem six_min (h : Triangle A.val B.val) : 6 ≤ ham A.val B.val := by
  obtain ⟨i,j,k,a,b,c,d,e,f,g,h,l,u,v,w,_⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [A.property.diag] at a
  have jk : j ≠ k := by rintro rfl; simp [A.property.diag] at b
  have ki : k ≠ i := by rintro rfl; simp [A.property.diag] at c
  have lo (p q r : Fin m) (ne : q ≠ r)
      (a : A.val p q = true) (b : B.val p q = false)
      (c : A.val p r = false) (d : B.val p r = true) :
      2 ≤ ∑ j, mismatch (A.val p j) (B.val p j) := by
    apply le_trans _ (sum_le_sum_of_subset (subset_univ {q,r}))
    simp [ne,a,b,c,d,mismatch]
  unfold ham
  apply le_trans _ (sum_le_sum_of_subset (subset_univ {i,j,k}))
  rw [sum_insert (by simp [ij,ki.symm]),sum_insert (by simp [jk]),sum_singleton]
  have := lo i j k jk a g d u
  have := lo j k i ki b h f w
  have := lo k i j ij c l e v
  omega

theorem display_sub {R C : Finset (Fin m)}
    (h : Within (· ∈ R) (· ∈ C) A.val B.val) : display A B ⊆ R ∪ C := by
  intro k hk
  rcases mem_union.mp hk with hr|hc
  · obtain ⟨j,ne⟩ := (mem_filter.mp hr).2
    exact mem_union_left _ (h k j ne).1
  obtain ⟨i,ne⟩ := (mem_filter.mp hc).2
  exact mem_union_right _ (h i k ne).2

theorem triple_le (p q r : Fin m) : ({p,q,r} : Finset _).card ≤ 3 := by
  have := card_insert_le p {q,r}
  have := card_insert_le q {r}
  have := card_singleton r
  omega

def region (a : Key m) (i j : Fin m) :=
  ({a.s,i,j} : Finset _) ∪ {a.x,a.x',a.y}

theorem forced_six {i j : Fin m} (sx : a.s ≠ a.x) (sx' : a.s ≠ a.x')
    (h : Within (· ∈ ({a.s,i,j} : Finset _)) (· ∈ ({a.x,a.x',a.y} : Finset _)) A.val B.val)
    (tr : Triangle A.val B.val) : short6 a A B := by
  refine ⟨tr,?_⟩
  obtain ⟨p,q,k,u,v,w,_,_,_,u',v',w',_⟩ := tr
  have pq : p ≠ q := by rintro rfl; simp [A.property.diag] at u
  have qk : q ≠ k := by rintro rfl; simp [A.property.diag] at v
  have kp : k ≠ p := by rintro rfl; simp [A.property.diag] at w
  have hu : A.val p q ≠ B.val p q := by simp [u,u']
  have hv : A.val q k ≠ B.val q k := by simp [v,v']
  have hw : A.val k p ≠ B.val k p := by simp [w,w']
  let T : Finset _ := {p,q,k}
  have sz : T.card = 3 := by simp [T,pq,qk,kp.symm]
  have hR : T = {a.s,i,j} := by
    apply eq_of_subset_of_card_le _ (sz.symm ▸ triple_le _ _ _)
    intro z hz; simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (h _ _ hu).1
    · exact (h _ _ hv).1
    · exact (h _ _ hw).1
  have hC : T = {a.x,a.x',a.y} := by
    apply eq_of_subset_of_card_le _ (sz.symm ▸ triple_le _ _ _)
    intro z hz; simp only [T,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact (h _ _ hw).2
    · exact (h _ _ hu).2
    · exact (h _ _ hv).2
  have hs : a.s ∈ T := hR.symm ▸ mem_insert_self _ _
  constructor
  · simpa [hC,sx,sx'] using hs
  rw [←hC]
  apply Subset.antisymm
  · intro k hk
    simp only [T,mem_insert,mem_singleton] at hk
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases hk with rfl|rfl|rfl
    · exact ⟨q,hu⟩
    · exact ⟨_,hv⟩
    · exact ⟨p,hw⟩
  simpa only [←hR,←hC,union_idempotent] using display_sub h

theorem small_join {i j : Fin m} (sx : a.s ≠ a.x) (sx' : a.s ≠ a.x')
    (h : Within (· ∈ ({a.s,i,j} : Finset _)) (· ∈ ({a.x,a.x',a.y} : Finset _)) A.val B.val)
    (hd : ham A.val B.val ≤ 6) (hc : (region a i j).card ≤ 5) : Joined a A B := by
  have four {X Y : State r c}
      (w : Within (· ∈ ({a.s,i,j} : Finset _)) (· ∈ ({a.x,a.x',a.y} : Finset _)) X.val Y.val)
      (sw : Switch X.val Y.val) : short4 a X Y := by
    have sub : display X Y ⊆ region a i j := display_sub w
    have miss : (region a i j \ display X Y).card ≤ 1 := by
      rw [card_sdiff_of_subset sub]
      have := four_shown sw
      omega
    have _ : Nonempty (Fin m) := ⟨a.s⟩
    obtain ⟨l,hl⟩ := card_le_one_iff_subset_singleton.mp miss
    refine ⟨sw,l,?_⟩
    intro v hv
    have he : v ∈ region a i j := by simp [region] at *; tauto
    by_cases e : v ∈ display X Y
    · exact mem_insert_of_mem e
    exact mem_insert.mpr (.inl (mem_singleton.mp (hl (mem_sdiff.mpr ⟨he,e⟩))))
  have unit {X Y : State r c}
      (w : Within (· ∈ ({a.s,i,j} : Finset _)) (· ∈ ({a.x,a.x',a.y} : Finset _)) X.val Y.val)
      (ad : X.val=Y.val ∨ Legal X.val Y.val) (sm : ham X.val Y.val ≤ 4) :
      X=Y ∨ short4 a X Y := by
    rcases ad with e|sw|tr
    · exact .inl (Subtype.ext e)
    · exact .inr (four w sw)
    have := six_min (A:=X) (B:=Y) tr
    omega
  rcases leg_connector A.property B.property hd h with (e|sw|tr)|⟨C,ex,ac,cb,h1,h2,w⟩
  · exact .inr ⟨A,.inl rfl,.inl (Subtype.ext e)⟩
  · exact .inr ⟨A,.inl rfl,.inr (four h sw)⟩
  · exact .inl (forced_six sx sx' h tr)
  exact .inr ⟨⟨C,ex⟩,unit w ac h1,unit (w.sym.trans h) cb h2⟩
end Q8.Rev
