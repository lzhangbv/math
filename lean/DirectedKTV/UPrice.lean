import DirectedKTV.UTag

/-!
# At most 29 bits for a fixed undirected frame and companion

Only the strictly upper triangular part on the eight labeled slots is
stored. Symmetry and the known zero diagonal recover all remaining bits,
even if a vertex occurs in several slots.
-/
noncomputable section
namespace Undir.Price
open Q8.Repair Undir.BoxTags Finset
open Q8.Sharp (Box)
open scoped Classical
variable {n : ℕ} {d : Margin n} {x y : State d} {b : Box n}

abbrev Edge := {e : Fin 8 × Fin 8 // e.1 < e.2}

set_option maxRecDepth 4096 in
theorem edge_count : Fintype.card Edge = 28 := by decide

private def numerate : Fin 8 ≃ Slot :=
  (Fintype.equivFinOfCardEq (by simp [Slot])).symm

private def label (b : Box n) (i : Fin 8) := atSlot b (numerate i)

private theorem label_mem {i : Fin n} (hi : i ∈ pool b) : ∃ a, label b a = i := by
  obtain ⟨x,hx⟩ := (slot_mem b i).mp hi
  exact ⟨numerate.symm x,by simp [label,hx]⟩

private def bits (b : Box n) (R : Table n) : Edge → Bool :=
  fun e => R (label b e.val.1) (label b e.val.2)

/-- Every candidate raw matrix is symmetric, including those inferred from
a witness that omits this condition. The companion and both endpoints are
symmetric and have zero diagonal. -/
private theorem inferred {R L : Table n} {red : Bool} {t : Lift.Index d}
    (hv : Record.Valid t b R L red) (hr : Raw d L (b.2 2) (b.2 0)) : Graph R := by
  constructor
  · intro i
    rw [hv.agree i i ((t.fst.1.property.diag i).trans (t.fst.2.property.diag i).symm)]
    exact t.fst.1.property.diag i
  intro i j
  have hs := hr.sym i j
  rw [hv.comp] at hs
  unfold companion at hs
  rw [t.fst.1.property.sym i j,t.fst.2.property.sym i j] at hs
  split at hs <;> simpa using hs

private def candidates (b : Box n) (x : State d) :=
  univ.filter fun R => Graph R ∧ Confined b R x.val

private theorem cost (b : Box n) (x : State d) : (candidates b x).card ≤ 2^28 := by
  let enc : ↥(candidates b x) → Edge → Bool := fun r => bits b r.val
  have hi : Function.Injective enc := by
    intro r s eq
    obtain ⟨hr,cr⟩ := (mem_filter.mp r.property).2
    obtain ⟨hs,cs⟩ := (mem_filter.mp s.property).2
    apply Subtype.ext
    funext i j
    by_cases h : i ∈ pool b ∧ j ∈ pool b
    · obtain ⟨a,rfl⟩ := label_mem h.1
      obtain ⟨f,rfl⟩ := label_mem h.2
      rcases lt_trichotomy a f with h'|h'|h'
      · exact congrFun eq ⟨(a,f),h'⟩
      · subst f
        rw [hr.diag,hs.diag]
      · rw [hr.sym,hs.sym]
        exact congrFun eq ⟨(f,a),h'⟩
    have h₁ : r.val i j = x.val i j := by by_contra hn; exact h (cr i j hn)
    have h₂ : s.val i j = x.val i j := by by_contra hn; exact h (cs i j hn)
    exact h₁.trans h₂.symm
  have hc := Fintype.card_le_of_injective enc hi
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,edge_count] at hc
  exact hc

private abbrev Packet (n : ℕ) := Table n × Table n × Bool

private def menu (x : State d) (b : Box n) : Finset (Packet n) :=
  near d (b.2 2) (b.2 0) ×ˢ (candidates b x ×ˢ univ)

private def accept (b : Box n) (u : Packet n) (t : Lift.Index d) :=
  Record.Valid t b u.2.1 u.1 u.2.2

theorem box_load (T : Finset (Lift.Index d)) (ht : ∀ t ∈ T, Tag x y b t) :
    ∑ t ∈ T, Lift.wt t ≤ (Fintype.card (State d):ℝ)*2^29 := by
  by_cases ne : T.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨_,_,_,_,_,_,ho⟩ := (ht w hw).2
    have hb : TwoSided.Framed Lift.wt (fun t => t ∈ T) (accept b) (menu x b) 1 := by
      constructor
      · intro t hm
        obtain ⟨R,L,red,hv,hc,hr,_⟩ := (ht t hm).2
        exact ⟨(L,R,red),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,inferred hv hr,hc⟩,mem_univ _⟩⟩,hv⟩
      · intro u _ s hs
        exact Record.unit_load s b u.2.1 u.1 u.2.2 hs
    have bound := TwoSided.bound hb Lift.wt_nn
    rw [mul_one] at bound
    refine le_trans (le_of_eq ?_) (bound.trans ?_)
    · apply sum_congr _ (fun _ _ => rfl)
      ext i; simp
    have cc : (menu x b).card ≤ Fintype.card (State d)*2^29 := by
      rw [menu,card_product,card_product,card_univ,Fintype.card_bool]
      exact Nat.mul_le_mul (near_count d ho) (Nat.mul_le_mul_right 2 (cost b x))
    exact_mod_cast cc
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
  positivity

theorem local_frames (x y : State d) (h : Switch x y) :
    ∃ m : Finset (Box n), TwoSided.Framed Lift.wt (fun t => W t x y) (Tag x y) m
      ((Fintype.card (State d):ℝ)*2^29) ∧ (m.card:ℝ) ≤ 1680*(n:ℝ)^4 := by
  obtain ⟨m,hm,hb⟩ := priced h
  refine ⟨m,⟨?_,fun _ _ _ ht => box_load _ ht⟩,hb⟩
  rintro t ⟨_,b,hv⟩
  exact ⟨b,hm b hv.1,hv⟩
end Undir.Price
