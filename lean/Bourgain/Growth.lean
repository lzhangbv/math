import Bourgain.CopiedCost
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}

theorem growth_iff (g : Generic u) :
    Growth u x ↔ cls u x ∈ bddHeight g.scale := mk_mem_bddHeight.symm

theorem Growth.zero (u : Ultrafilter (Obs R)) : Growth u (fun _ => 0) :=
  ⟨0,Eventually.of_forall fun _ => by simp⟩

theorem Growth.div (g : Generic u) (hx : Growth u x) (hy : Growth u y) :
    Growth u (fun i => x i / y i) := by
  rw [growth_iff g] at *
  have h := (bddHeight g.scale).div_mem hx hy
  unfold cls at h
  rw [← mk_div] at h
  exact h

theorem Growth.mul (g : Generic u) (hx : Growth u x) (hy : Growth u y) :
    Growth u (fun i => x i * y i) := by
  rw [growth_iff g] at *
  have h := (bddHeight g.scale).mul_mem hx hy
  unfold cls at h
  rw [← map_mul] at h
  exact h

theorem Growth.sub (g : Generic u) (hx : Growth u x) (hy : Growth u y) :
    Growth u (fun i => x i - y i) := by
  rw [growth_iff g] at *
  have h := (bddHeight g.scale).sub_mem hx hy
  unfold cls at h
  rw [← map_sub] at h
  exact h

theorem Growth.sum {s : Finset I} {f : I → Obs R → QI}
    (g : Generic u) (hf : ∀ i ∈ s, Growth u (f i)) :
    Growth u (fun w => ∑ i ∈ s, f i w) := by
  rw [growth_iff g]
  have h : ∑ i ∈ s, cls u (f i) ∈ bddHeight g.scale :=
    sum_mem fun i hi => (growth_iff g).mp (hf i hi)
  unfold cls at h
  rw [← map_sum] at h
  have he : (∑ i ∈ s, f i) = (fun w => ∑ i ∈ s, f i w) := funext fun w => sum_apply _ _ _
  rw [he] at h
  exact h

theorem section_of_event {p : Obs R → Prop} (h : ∀ᶠ w in u, p w) :
    ∃ f : Pool R → Obs R, ∀ᶠ w : Obs R in u, (f w.P).P = w.P ∧ p (f w.P) := by
  let f (P : Pool R) :=
    if hs : ∃ w : Obs R, w.P = P ∧ p w then Classical.choose hs else h.exists.choose
  refine ⟨f,?_⟩
  filter_upwards [h] with w hw
  have he : ∃ z : Obs R, z.P = w.P ∧ p z := ⟨w,rfl,hw⟩
  simp only [f,dite_eq_left he]
  exact Classical.choose_spec he

theorem Growth.section {s : Finset I} {f : I → Obs R → QI} {p : Obs R → Prop}
    (hf : ∀ i ∈ s, Growth u (f i)) (hy : Growth u y) (hp : ∀ᶠ w in u, p w) :
    ∃ σ : Pool R → Obs R, (∀ᶠ w : Obs R in u, (σ w.P).P = w.P ∧ p (σ w.P)) ∧
    Growth u (y ∘ σ ∘ Obs.P) ∧ ∀ i ∈ s, Growth u (f i ∘ σ ∘ Obs.P) := by
  choose! c hc using hf
  obtain ⟨C,hC⟩ := hy
  obtain ⟨σ,hσ⟩ := section_of_event (hp.and (hC.and
    ((eventually_all_finite s.finite_toSet).mpr hc)))
  refine ⟨σ,hσ.mono fun _ h => ⟨h.1,h.2.1⟩,⟨C,?_⟩,fun i hi => ⟨c i,?_⟩⟩
  · filter_upwards [hσ] with w hw
    simpa only [hw.1,comp_apply] using hw.2.2.1
  · filter_upwards [hσ] with w hw
    simpa only [hw.1,comp_apply] using hw.2.2.2 i hi

end Bourgain.Adelic
