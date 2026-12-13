import Bourgain.Growth
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}

/-- Given a linear identity over arbitrary functions on the pools,
choose a solution with bounded height. A pivot is evaluated on one actual
observation per pool, subject to all the current height constraints.
This implements the minor argument without a rank stratification. -/
theorem bounded_solution (g : Generic u) (s : Finset I) (f : I → Obs R → QI)
    (y : Obs R → QI) (a : I → Pool R → QI)
    (hf : ∀ i ∈ s, Growth u (f i)) (hy : Growth u y)
    (he : ∀ᶠ w : Obs R in u, ∑ i ∈ s, a i w.P * f i w = y w) :
    ∃ b : I → Pool R → QI, (∀ i ∈ s, Growth u (b i ∘ Obs.P)) ∧
      ∀ᶠ w : Obs R in u, ∑ i ∈ s, b i w.P * f i w = y w := by
  induction s using Finset.induction_on generalizing f y a with
  | empty => exact ⟨a,by simp,he⟩
  | @insert j s hj ih =>
    have hf' (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    by_cases hz : ∀ᶠ w in u, f j w = 0
    · obtain ⟨b,hb,hb'⟩ := ih f y a hf' hy (by
        filter_upwards [hz,he] with w hw he'
        simpa only [sum_insert hj,hw,mul_zero,zero_add] using he')
      let b' (i : I) := if i = j then (fun _ : Pool R => (0:QI)) else b i
      have hbs (i) (hi : i ∈ s) : b' i = b i :=
        ite_eq_right (ne_of_mem_of_not_mem hi hj)
      refine ⟨b',?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · simpa [b',comp_def] using Growth.zero u
        · rw [hbs i hi];exact hb i hi
      · filter_upwards [hz,hb'] with w hw he'
        rw [sum_insert hj,hw,mul_zero,zero_add,← he']
        exact sum_congr rfl fun i hi => by rw [hbs i hi]
    have hn := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hz)
    obtain ⟨σ,hσ,hY,hF⟩ := Growth.section hf hy (hn.and he)
    let l (i : I) (P : Pool R) := f i (σ P) / f j (σ P)
    let m (P : Pool R) := y (σ P) / f j (σ P)
    have hFj := hF j (mem_insert_self j s)
    have hl (i) (hi : i ∈ s) : Growth u (l i ∘ Obs.P) :=
      Growth.div g (hF i (mem_insert_of_mem hi)) hFj
    have hm : Growth u (m ∘ Obs.P) := Growth.div g hY hFj
    have hfj := hf j (mem_insert_self j s)
    let F (i : I) (w : Obs R) := f i w - l i w.P * f j w
    let Y (w : Obs R) := y w - m w.P * f j w
    have hF' (i) (hi : i ∈ s) : Growth u (F i) :=
      Growth.sub g (hf' i hi) (Growth.mul g (hl i hi) hfj)
    have hY' : Growth u Y := Growth.sub g hy (Growth.mul g hm hfj)
    have ha : ∀ᶠ w : Obs R in u, ∑ i ∈ s, a i w.P * F i w = Y w := by
      filter_upwards [he,hσ] with w hw hσ'
      obtain ⟨hP,hj',hrow⟩ := hσ'
      rw [hP,sum_insert hj] at hrow
      have hp : a j w.P + ∑ i ∈ s, a i w.P * l i w.P = m w.P := by
        unfold l m
        simp only [← mul_div_assoc,← Finset.sum_div]
        rw [← hrow,add_div,mul_div_cancel_right₀ _ hj']
      rw [sum_insert hj] at hw
      unfold F Y
      simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
      rw [← hw,← hp]
      ring
    obtain ⟨b,hb,hb'⟩ := ih F Y a hF' hY' ha
    let b' (i : I) (P : Pool R) :=
      if i = j then m P - ∑ k ∈ s, b k P * l k P else b i P
    have hbs (i) (hi : i ∈ s) (P) : b' i P = b i P :=
      ite_eq_right (ne_of_mem_of_not_mem hi hj)
    refine ⟨b',?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [b',comp_def,ite_true]
        exact Growth.sub g hm (Growth.sum (s := s) (f := fun k w => b k w.P * l k w.P)
          g fun k hk => Growth.mul g (hb k hk) (hl k hk))
      · have hi' : b' i = b i := funext (hbs i hi)
        rw [hi'];exact hb i hi
    · filter_upwards [hb'] with w hw
      have eq := sum_congr (s₁ := s) (s₂ := s) rfl (fun i hi =>
        congrArg (fun q => q * f i w) (hbs i hi w.P))
      rw [sum_insert hj,eq]
      unfold F Y at hw
      simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul] at hw
      simp only [b',ite_true]
      linear_combination hw

end Bourgain.Adelic
