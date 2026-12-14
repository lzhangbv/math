import DirectedKTV.WUKey

/-! The signed orientation bit and the incidence pairing estimate each
cost a factor of two. Injectivity of the repair fixes the raw negative
corner as soon as the transition and projected key are known. -/
noncomputable section
namespace Undir.Rev
open Finset
open Q8.Repair (Margin Table)
open Q8.Weighted (mult Pins)
open scoped Classical
variable {n : ℕ} {d : Margin n}

theorem companion_bound (d : Margin n) {x y : Fin n} (ho : d y ≤ d x) :
    (near d x y).card ≤ Fintype.card (State d) := by
  let enc : ↥(near d x y) → State d := fun A =>
    ⟨Rev.map d x y A.val, repaired (mem_filter.mp A.property).2 ho⟩
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective enc
  intro A B he
  exact Subtype.ext (inj (mem_filter.mp A.property).2 (mem_filter.mp B.property).2
    ho (congrArg Subtype.val he))

theorem key_load (X Y : State d) (k : Key n) :
    (∑ i : Lift.Index d with tag X Y k i, Lift.wt i * mult (Lift.full i) k.box) ≤
      (Fintype.card (State d):ℝ)*4 := by
  by_cases ne : ∃ i, tag X Y k i
  · obtain ⟨_,R,_,_,ha,_,_,_,ho⟩ := ne
    let C := near d (k.box.2 2) (k.box.2 0) ×ˢ (univ : Finset Bool)
    let valid := fun (p : Table n × Bool) (i : Lift.Index d) =>
      Record.Valid i k.box R p.1 p.2 ∧ Pins (Lift.full i) k.box
    have f : TwoSided.Framed (fun i => Lift.wt i * mult (Lift.full i) k.box)
        (tag X Y k) valid C 2 := by
      constructor
      · intro i h
        obtain ⟨R',L,red,ha',hv,hp,hr,_⟩ := h
        have er := Key.unique ha ha'
        subst R'
        exact ⟨(L,red),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,mem_univ _⟩,hv,hp⟩
      · intro p _ s hs
        exact Undir.Weighted.pinned_load s k.box R p.1 p.2 hs
    have b := TwoSided.bound f (fun i => mul_nonneg (Lift.wt_nn i) (by unfold mult; positivity))
    have mm : C.card ≤ Fintype.card (State d) * 2 := by
      unfold C
      rw [card_product,card_univ,Fintype.card_bool]
      exact Nat.mul_le_mul_right _ (companion_bound _ ho)
    apply b.trans
    rw [show (4:ℝ) = 2 * 2 by norm_num,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mm) (by norm_num)
  · have empty : (univ.filter (tag X Y k)) = ∅ := by ext t; simp [not_exists.mp ne t]
    rw [empty,sum_empty]
    positivity

def bill (t : Lift.Index d) (x y : State d) : ℝ :=
  ∑ k ∈ menu x y with tag x y k t, mult (Lift.full t) k.box

def total (x y : State d) := ∑ t : Lift.Index d, Lift.wt t * bill t x y

theorem capacity (x y : State d) :
    total x y ≤ (Fintype.card (State d):ℝ) * (10000 * (n:ℝ)^3) *
      (if Switch x y then 1 else 0) := by
  by_cases hs : Switch x y
  · rw [ite_eq_left hs,mul_one]
    unfold total bill
    simp_rw [sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    trans ∑ _k ∈ menu x y, ((Fintype.card (State d):ℝ)*4)
    · apply sum_le_sum
      intro k _
      rw [← sum_filter]
      exact key_load x y k
    rw [sum_const,nsmul_eq_mul]
    have bnd : ((menu x y).card:ℝ) ≤ 2500*(n:ℝ)^3 := by exact_mod_cast menu_size x y
    apply (mul_le_mul_of_nonneg_right bnd (by positivity)).trans
    exact le_of_eq (by ring)
  simp [total,bill,menu,hs]

end Undir.Rev
