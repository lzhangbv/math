import Bourgain.Classes
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open OAI.NumberTheory.Transcendence.Fields
variable {D : Type} [Fintype D]
variable {g : Generic u} {s : Finset I} {z : I → FieldAt u QI}

/-- A linear relation destroyed by reweighting has a witness in which
all ratios are moving constants, after rescaling by low elements. -/
theorem extract_relation (s : Finset I) (z d : I → FieldAt u QI)
    (hz : ∀ i ∈ s, Regular g (z i)) (hs : ∑ i ∈ s, z i = 0)
    (hn : ∑ i ∈ s, d i * z i ≠ 0) :
    ∃ (t : Finset I) (a : I → FieldAt u QI), t ⊆ s ∧
      (∀ i ∈ t, a i ∈ low g ∧ a i ≠ 0) ∧
      (∑ i ∈ t, a i * z i = 0) ∧ (∑ i ∈ t, d i * (a i * z i) ≠ 0) ∧
      ∀ i ∈ t, ∀ j ∈ t, (a i * z i) / (a j * z j) ∈ moving g := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    by_cases hm : ∀ i ∈ s, ∀ j ∈ s, z i / z j ∈ moving g
    · exact ⟨s,fun _ => 1,Subset.rfl,fun _ _ => ⟨one_mem _,one_ne_zero⟩,
        by simpa,by simpa,by simpa⟩
    push Not at hm
    obtain ⟨i,hi,j,hj,hij⟩ := hm
    have he : ¬∀ f, Respects g f → f (logForm g (z i)) = f (logForm g (z j)) :=
      fun h => hij ((hz i hi).relative (hz j hj) h)
    push Not at he
    obtain ⟨f,hf,hne⟩ := he
    let v := fun k => f (logForm g (z k))
    have hp : ∃ k ∈ s, (∑ l ∈ s, d l * (v l * z l)) ≠ v k * (∑ l ∈ s, d l * z l) := by
      by_contra! h
      exact hne (mul_right_cancel₀ hn ((h i hi).symm.trans (h j hj)))
    obtain ⟨k,hk,hbad⟩ := hp
    let c (l) := v l - v k
    let T := s.filter fun l => c l ≠ 0
    have hT : T ⊂ s := filter_ssubset.mpr ⟨k,hk,by simp [c]⟩
    have hc (l) (hl : l ∈ T) : c l ∈ low g :=
      sub_mem ((hz l (hT.1 hl)).log _ hf) ((hz k hk).log _ hf)
    have hreg (l) (hl : l ∈ T) : Regular g (c l*z l) :=
      (Regular.of_low (hc l hl) (mem_filter.mp hl).2).mul (hz l (hT.1 hl))
    have hzero : ∑ l ∈ T, c l * z l = 0 := by
      rw [show ∑ l ∈ T, c l * z l = ∑ l ∈ s, c l * z l from
        sum_subset hT.1 fun l hl hnl => by
          rw [show c l = 0 from by_contra fun h => hnl (mem_filter.mpr ⟨hl,h⟩),zero_mul]]
      simp only [c,sub_mul,sum_sub_distrib,← Finset.mul_sum,hs,mul_zero,sub_zero]
      exact log_sum_zero f hs
    have hnon : ∑ l ∈ T, d l * (c l * z l) ≠ 0 := by
      rw [show ∑ l ∈ T, d l * (c l * z l) = ∑ l ∈ s, d l * (c l * z l) from
        sum_subset hT.1 fun l hl hnl => by
          rw [show c l = 0 from by_contra fun h => hnl (mem_filter.mpr ⟨hl,h⟩),zero_mul,mul_zero]]
      simp only [c,sub_mul,mul_sub,sum_sub_distrib,mul_left_comm (d _) (v k),
        ← Finset.mul_sum]
      exact sub_ne_zero.mpr hbad
    obtain ⟨t,a,ht,ha,h0,h1,hm⟩ := ih T hT (fun l => c l * z l) hreg hzero hnon
    refine ⟨t,fun l => a l * c l,ht.trans hT.1,
      fun l hl => ⟨mul_mem (ha l hl).1 (hc l (ht hl)),
        mul_ne_zero (ha l hl).2 (mem_filter.mp (ht hl)).2⟩,?_,?_,?_⟩
    · simpa only [mul_assoc] using h0
    · simpa only [mul_assoc] using h1
    · simpa only [mul_assoc] using hm

theorem split_relation (hz : ∀ i ∈ s, Regular g (z i)) (hs : ∑ i ∈ s, z i = 0)
    (d : I → FieldAt u QI)
    (hd : ∀ i ∈ s, ∀ j ∈ s, Same g (z i) (z j) → d i = d j) :
    ∑ i ∈ s, d i * z i = 0 := by
  by_contra hn
  obtain ⟨t,a,ht,ha,h0,h1,hm⟩ := extract_relation s z d hz hs hn
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (show t ≠ ∅ by
    intro h;rw [h,sum_empty] at h1;exact h1 rfl)
  apply h1
  rw [← show d j * (∑ i ∈ t, a i * z i) = 0 by rw [h0,mul_zero],Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := (Same.of_moving (hm i hi j hj)).cancel_low
    (ha i hi).1 (ha j hj).1 (ha i hi).2 (ha j hj).2
  rw [hd i (ht hi) j (ht hj) e]

end Bourgain.Adelic
