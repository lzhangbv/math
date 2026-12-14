import DirectedKTV.WUSquare

/-! Each charged switch misses at most one of the four leg labels. -/
noncomputable section
namespace Undir.Rev
open Q8.Repair (Margin Table ham ham_tri ham_symm)
open Undir.Project Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : Table n} {s x y z r t : Fin n} {X Y : State d}
    {h : Bool}

def Exposed (s x z y : Fin n) (X Y : State d) :=
  ∃ F : Finset (Fin n), F.card ≤ 5 ∧ s ∈ F ∧ x ∈ F ∧ z ∈ F ∧ y ∈ F ∧ LocalStep F X Y

def Join (s x z y : Fin n) (X Y : State d) :=
  ∃ C, (X = C ∨ Exposed s x z y X C) ∧ (C = Y ∨ Exposed s x z y C Y)

theorem small (F : Finset (Fin n)) (k : F.card ≤ 5) (hs : s ∈ F)
    (hx : x ∈ F) (hz : z ∈ F) (hy : y ∈ F)
    (hi : Inside F X Y) (hd : ham X.val Y.val ≤ 12) : Join s x z y X Y := by
  obtain ⟨p,l,e,m,hb,h⟩ := connect hi 2 hd
  have u (i : ℕ) (ii : i < l) : Exposed s x z y (p i) (p (i+1)) :=
    ⟨F,k,hs,hx,hz,hy,h i ii⟩
  rw [← e,← m]
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl|rfl|rfl
  · exact ⟨_,.inl rfl,.inl rfl⟩
  · exact ⟨_,.inl rfl,.inr (u 0 (by decide))⟩
  exact ⟨_,.inr (u 0 (by decide)),.inr (u 1 (by decide))⟩

theorem first (xy : x ≠ y) (e : Y.val = sq s r x y X.val) :
    X = Y ∨ Exposed s x z y X Y := by
  let F := [s,x,z,y,r].toFinset
  apply (one_sq (R:=F) xy (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) e).imp_right
  exact fun step => ⟨F,List.toFinset_card_le _,by simp [F],by simp [F],by simp [F],by simp [F],step⟩

theorem last (zy : z ≠ y) (e : Y.val = sq s t z y X.val) :
    X = Y ∨ Exposed s x z y X Y := by
  let F := [s,x,z,y,t].toFinset
  apply (one_sq (R:=F) zy (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F]) e).imp_right
  exact fun step => ⟨F,List.toFinset_card_le _,by simp [F],by simp [F],by simp [F],by simp [F],step⟩

set_option maxHeartbeats 600000 in
theorem six (all : [s,x,z,y,r,t].Nodup) (a : Pivot A X r x y h) (b : Pivot B Y t z y h)
    (e : B = flip s x z A) (ax : A s x = h) (az : A s z = !h) :
    Join s x z y X Y := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,or_false,
    not_or,List.nodup_nil,and_true] at all
  obtain ⟨⟨sx,sz,sy,sr,st⟩,⟨xz,xy,xr,xt⟩,⟨zy,zr,zt⟩,⟨yr,yt⟩,rt⟩ := all
  obtain ⟨ex,ar,ay⟩ := a.spec xy
  obtain ⟨ey,bz,byy⟩ := b.spec zy
  have idem : sq s r x y X.val = sq s t z y Y.val := by
    rw [ex,ey,sq,sq,inverse,inverse,e,cyclic sx sy sz xy xz (Ne.symm zy)]
  have hx : X.val s x = h := by simp [ex,flip,area,sr,xr,ax]
  have hz : X.val s z = !h := by simp [ex,flip,area,sr,zr,az]
  have hr : X.val r y = h := by simp [ex,flip,area,ay]
  have ha : X.val r x = !h := by simp [ex,flip,area,ar]
  have ht : X.val t z = h := by
    rw [←bz,ex,e]; simp [flip,area,(Ne.symm rt),zr,(Ne.symm st),(Ne.symm sz)]
  have hb : X.val t y = !h := by
    rw [←byy,ex,e]; simp [flip,area,(Ne.symm rt),yr,(Ne.symm st),(Ne.symm sy)]
  by_cases hc : X.val s y = !h
  · let C : State d := ⟨_,exact_four sr sx sy (Ne.symm xr) (Ne.symm yr) xy hx hc hr ha⟩
    have e2 : Y.val = sq s t z y C.val := by
      change Y.val = sq s t z y (sq s r x y X.val)
      rw [idem,twice]
    exact ⟨C,first xy rfl,last zy e2⟩
  · have h' : X.val s y = !(!h) := by cases h <;> simpa using hc
    have h'' : X.val t z = !(!h) := by simpa using ht
    let C : State d := ⟨_,exact_four st sz sy (Ne.symm zt) (Ne.symm yt) zy hz h' hb h''⟩
    have e2 : Y.val = sq s r x y C.val := by
      change Y.val = sq s r x y (sq s t z y X.val)
      rw [comm,idem,twice]
    exact ⟨C,last zy rfl,first xy e2⟩

theorem short (a : Pivot A X r x y h) (b : Pivot B Y t z y h)
    (e : B = flip s x z A) (ax : A s x = h) (az : A s z = !h) :
    Join s x z y X Y := by
  let U := [s,x,z,y,r,t]
  by_cases he : U.Nodup
  · exact six he a b e ax az
  have card : U.toFinset.card ≤ 5 := by
    have le : U.toFinset.card ≤ 6 := List.toFinset_card_le _
    have hn : U.toFinset.card ≠ 6 := fun eq => he
      ((Multiset.toFinset_card_eq_card_iff_nodup (m:=(U:Multiset (Fin n)))).mp eq)
    omega
  apply small U.toFinset card (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U])
  · intro i j ne
    have c : area r x y i j ∨ area t z y i j ∨ area s x z i j := by
      by_cases ha : A i j = X.val i j
      · by_cases hb : B i j = Y.val i j
        · right;right;by_contra hn
          exact ne (ha.symm.trans ((show A i j = B i j by simp [e,flip,hn]).trans hb))
        exact .inr (.inl (b.loc.2 _ _ hb))
      exact .inl (a.loc.2 _ _ ha)
    simp only [U, List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false]
    unfold area at c; grind
  have hx := fix_ham a.loc
  rw [ham_symm] at hx
  exact (ham_tri _ A _).trans (Nat.add_le_add hx ((ham_tri _ B _).trans
    (Nat.add_le_add (at_bound e) (fix_ham b.loc))))

end Undir.Rev
