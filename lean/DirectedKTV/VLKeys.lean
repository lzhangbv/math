import DirectedKTV.VLMenu

/-! Ordered labels of a chordless triple and the full record count. -/
noncomputable section
namespace Q8.Rev
open Finset Repair Kernel Incidence Partition Moves Sharp
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {U V : State r c} {a : Key m}
  {t : Index r c}

def sixWords (A : Finset (Fin m)) : Finset (Four m) :=
  A.biUnion fun y => (A.erase y).biUnion fun x =>
    ((A.erase y).erase x).image fun w => (y,x,w,y)

theorem six_mem (g : short6 a U V) : core a ∈ sixWords (display U V) := by
  obtain ⟨tr,sy,e⟩ := g
  have lo := display6 tr
  rw [←e] at lo ⊢
  have xy : a.x ≠ a.y := by
    intro h
    rw [h,insert_comm,insert_eq_of_mem (mem_singleton_self _)] at lo
    have k := card_insert_le a.x' {a.y}
    rw [card_singleton] at k; omega
  have wx : a.x' ≠ a.x := by
    intro h
    rw [h,insert_idem] at lo
    have k := card_insert_le a.x {a.y}
    rw [card_singleton] at k; omega
  have wy : a.x' ≠ a.y := by
    intro h
    rw [h,insert_eq_of_mem (mem_singleton_self _)] at lo
    have k := card_insert_le a.x {a.y}
    rw [card_singleton] at k; omega
  exact mem_biUnion.mpr ⟨a.y,by simp,mem_biUnion.mpr
    ⟨a.x,by simp [xy],mem_image.mpr ⟨a.x',by simp [wy,wx],by simp [core,sy]⟩⟩⟩

theorem six_size (g : Triangle U.val V.val) : (sixWords (display U V)).card ≤ 6 := by
  have h : (display U V).card ≤ 3 := by
    obtain ⟨p,q,k,_,_,_,_,_,_,_,_,_,_,_,_,out⟩ := g
    have sub : display U V ⊆ ({p,q,k} : Finset _) := by
      intro i hi
      simp only [mem_insert,mem_singleton]
      rcases mem_union.mp hi with h|h
      · obtain ⟨j,e⟩ := (mem_filter.mp h).2
        by_contra no
        exact e (out i j (fun l => no l.1))
      · obtain ⟨j,e⟩ := (mem_filter.mp h).2
        by_contra no
        exact e (out j i (fun l => no l.2.1))
    have p1 := card_insert_le p {q,k}
    have p2 := card_insert_le q {k}
    rw [card_singleton] at p2
    exact (card_le_card sub).trans (by omega)
  apply card_biUnion_le.trans
  trans ∑ _ ∈ display U V, 2
  · refine sum_le_sum fun y hy => card_biUnion_le.trans ?_
    have hi := card_erase_add_one hy
    trans ∑ _ ∈ (display U V).erase y, 1
    · apply sum_le_sum
      intro x hx
      have hj := card_erase_add_one hx
      exact card_image_le.trans (by omega)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]; omega
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id]; omega

def keys (r c : Margin m) (A : Finset (Four m)) : Finset (Key m) :=
  ((univ : Finset Bool) ×ˢ Reduced.active r ×ˢ Reduced.active c ×ˢ A).image fun t =>
    pack t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2

theorem keys_mem {A : Finset (Four m)} (h : Weighted.Pins t a.box) (g : core a ∈ A) :
    a ∈ keys r c A := by
  obtain ⟨j,z,_⟩ := pins_active h
  exact mem_image.mpr ⟨(a.vert,a.j,a.z,core a),
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨j,mem_product.mpr ⟨z,g⟩⟩⟩, rfl⟩

theorem keys_size (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (A : Finset (Four m)) : (keys r c A).card ≤ 2 * (n * (n * A.card)) := by
  apply card_image_le.trans
  simp only [card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hc))
end Q8.Rev
