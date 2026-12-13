import Bourgain.JetProduct
noncomputable section
open Finset Function
open scoped Classical
namespace Bourgain.Jets
variable {k E : Type} [Field k] [Field E] [Algebra k E]
  (A : Type) [Field A] [Algebra A E] (D : Derivation k E E) {x y : E}
variable {B L : Subfield E} {ι : Type} [Fintype ι]

structure Adapted (D : Derivation k E E) (B L : Subfield E) : Prop where
  stable : ∀ b ∈ B, D b ∈ B
  kills : ∀ l ∈ L, D l = 0

def Split (B L : Subfield E) (x : E) := ∃ b ∈ B, ∃ l ∈ L, b ≠ 0 ∧ l ≠ 0 ∧ x = b*l

theorem Split.inv (hx : Split B L x) : Split B L x⁻¹ := by
  obtain ⟨b,hb,l,hl,hb',hl',rfl⟩ := hx
  exact ⟨b⁻¹,inv_mem hb,l⁻¹,inv_mem hl,inv_ne_zero hb',inv_ne_zero hl',mul_inv _ _⟩

variable {D}

theorem Adapted.log_mem (h : Adapted D B L) (hx : Split B L x) : D x / x ∈ B := by
  obtain ⟨b,hb,l,hl,_,hl',rfl⟩ := hx
  rw [D.leibniz,h.kills l hl,smul_zero,zero_add,smul_eq_mul,mul_comm l,
    mul_div_mul_right _ _ hl']
  exact div_mem (h.stable b hb) hb

theorem Adapted.orbit (h : Adapted D B L) (b : E) (hb : b ∈ B) (l : E) (hl : l ∈ L)
    (n : ℕ) : ∃ c ∈ B, D^[n] (b*l) = c*l := by
  induction n with
  | zero => exact ⟨b,hb,rfl⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    exact ⟨D c,h.stable _ hc,by
      rw [iterate_succ_apply',he,D.leibniz,h.kills l hl,smul_zero,zero_add,smul_eq_mul,mul_comm]⟩

theorem iter_sum (z : ι → E) (n : ℕ) : D^[n] (∑ i, z i) = ∑ i, D^[n] (z i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, map_sum]

theorem iter_add (x y : E) (n : ℕ) : D^[n] (x+y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate_succ_apply', ih, map_add]

variable (h : Adapted D B L) (hB : ∀ b ∈ B, b ∈ (algebraMap A E).range)
include h hB

theorem finite_orbit (z : ι → E) (hz : ∀ i, Split B L (z i)) :
    (Submodule.span A (Set.range fun n : ℕ => D^[n] (∑ i, z i))).FG := by
  unfold Split at hz
  choose b hb l hl hh using hz
  apply (Submodule.fg_span (R := A) (Set.finite_range l)).of_le
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl⟩
  change D^[n] (∑ i, z i) ∈ Submodule.span A (Set.range l)
  rw [iter_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [(hh i).2.2]
  obtain ⟨c,hc,he⟩ := h.orbit _ (hb i) _ (hl i) n
  obtain ⟨a,rfl⟩ := hB c hc
  rw [he,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem closed_orbit (hx : Split B L x) (hx' : x ∈ (algebraMap A E).range) (n : ℕ) :
    D^[n] x ∈ (algebraMap A E).range := by
  obtain ⟨b,hb,l,hl,hn,_,rfl⟩ := hx
  obtain ⟨c,hc,he⟩ := h.orbit _ hb _ hl n
  obtain ⟨a,ha⟩ := hB b hb
  have hi : b⁻¹ ∈ (algebraMap A E).range := ⟨a⁻¹,by rw [map_inv₀,ha]⟩
  have hh := mul_mem hi hx'
  rw [inv_mul_cancel_left₀ hn] at hh
  rw [he]; exact mul_mem (hB c hc) hh

theorem circle_log [CharZero E] (z : ι → E) (hz : ∀ i, Split B L (z i))
    (hx : Split B L x) (hx' : x ∈ (algebraMap A E).range)
    (hu : ∑ i, z i ≠ 0) (hv : ∑ i, (z i)⁻¹ ≠ 0)
    (he : (∑ i, z i) * (∑ i, (z i)⁻¹) = 1+1+x+x⁻¹) :
    IsAlgebraic A (D (∑ i, z i) / (∑ i, z i)) := by
  apply algebraic_log A D hu hv (finite_orbit A h hB z hz)
    (finite_orbit A h hB _ fun i => (hz i).inv)
  intro i
  have h1 : Split B L 1 := ⟨1,one_mem _,1,one_mem _,one_ne_zero,one_ne_zero,(one_mul 1).symm⟩
  have hh := closed_orbit A h hB h1 (one_mem _) i
  have hi : x⁻¹ ∈ (algebraMap A E).range := by
    obtain ⟨a,rfl⟩ := hx'
    exact ⟨a⁻¹,map_inv₀ _ _⟩
  rw [he,iter_add,iter_add,iter_add]
  exact add_mem (add_mem (add_mem hh hh) (closed_orbit A h hB hx hx' i))
    (closed_orbit A h hB hx.inv hi i)

end Bourgain.Jets
