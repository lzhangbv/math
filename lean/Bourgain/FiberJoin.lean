import Bourgain.FiberTest
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
noncomputable section
open Finset Filter MvPolynomial Function
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain.Fiber
open Ultrafield
variable {I J Y F σ : Type} [Field F] {u : Ultrafilter I} {v : Ultrafilter J}
  {a : I → J} {t : σ → I → F}
variable {w : Ultrafilter Y} {b : Y → J}

/-- A filter of pairs in the same fiber. Only the coefficients of the
test polynomial may see the first component. -/
def joinFilter (u : Ultrafilter I) (w : Ultrafilter Y) (a : I → J)
    (b : Y → J) (t : σ → I → F) : Filter (Y × I) where
  sets := {s | ∃ D ∈ u, ∃ p : MvPolynomial σ (Y → F), ∀ᶠ y in w,
    atIndex p y ≠ 0 ∧ ∀ i ∈ D, b y = a i →
      MvPolynomial.eval (fun k => t k i) (atIndex p y) ≠ 0 → (y,i) ∈ s}
  univ_sets := ⟨Set.univ,univ_mem,1,Eventually.of_forall fun y =>
    ⟨by simp [atIndex], fun _ _ _ _ => trivial⟩⟩
  sets_of_superset := by
    rintro s s' ⟨D,hD,p,hp⟩ h
    exact ⟨D,hD,p,hp.mono fun y hy =>
      ⟨hy.1,fun i hi he hn => h (hy.2 i hi he hn)⟩⟩
  inter_sets := by
    rintro s s' ⟨D,hD,p,hp⟩ ⟨D',hD',q,hq⟩
    refine ⟨D ∩ D',inter_mem hD hD',p*q,?_⟩
    filter_upwards [hp,hq] with y hy hy'
    have e : atIndex (p*q) y = atIndex p y * atIndex q y := map_mul _ _ _
    rw [e]
    refine ⟨mul_ne_zero hy.1 hy'.1,fun i hi he hn => ?_⟩
    rw [map_mul] at hn
    exact ⟨hy.2 i hi.1 he (left_ne_zero_of_mul hn),hy'.2 i hi.2 he (right_ne_zero_of_mul hn)⟩

theorem Fresh.proper (ht : Fresh u v a t) (ha : Tendsto a u v) (hb : Tendsto b w v) :
    (joinFilter u w a b t).NeBot := by
  rw [neBot_iff,Ne,← empty_mem_iff_bot]
  rintro ⟨D,hD,p,hp⟩
  let good (y : Y) := atIndex p y ≠ 0 ∧ ∀ i ∈ D, b y = a i →
    MvPolynomial.eval (fun k => t k i) (atIndex p y) ≠ 0 → False
  have he : ∀ᶠ j in v, ∃ y, b y = j ∧ good y := by
    rw [← Ultrafilter.unique v (g := Filter.map b w) hb]
    exact eventually_map.mpr (hp.mono fun y hy => ⟨y,rfl,hy⟩)
  let y0 := hp.exists.choose
  let f (j : J) := if h : ∃ y, b y = j ∧ good y then Classical.choose h else y0
  have hf : ∀ᶠ j in v, b (f j) = j ∧ good (f j) := by
    filter_upwards [he] with j hj
    simp only [f,dite_eq_left hj]
    exact Classical.choose_spec hj
  let q := MvPolynomial.map (pre F f) p
  have eq (j : J) : atIndex q j = atIndex p (f j) := by
    unfold q atIndex
    rw [MvPolynomial.map_map]
    rfl
  have hq : ∀ᶠ j in v, atIndex q j ≠ 0 := by
    filter_upwards [hf] with j hj
    rw [eq]
    exact hj.2.1
  obtain ⟨i,hi,he',hn⟩ := ((show ∀ᶠ i in u, i ∈ D from hD).and
    ((ha.eventually hf).and (ht q hq))).exists
  rw [eq] at hn
  exact he'.2.2 i hi he'.1 hn

theorem Fresh.join (ht : Fresh u v a t) (ha : Tendsto a u v) (hb : Tendsto b w v) :
    ∃ z : Ultrafilter (Y × I), Tendsto Prod.fst (z : Filter (Y × I)) (w : Filter Y) ∧
      Tendsto Prod.snd (z : Filter (Y × I)) (u : Filter I) ∧
      (∀ᶠ p : Y × I in z, b p.1 = a p.2) ∧
      Fresh z w Prod.fst (fun k p => t k p.2) := by
  let := ht.proper ha hb
  let f := joinFilter u w a b t
  refine ⟨Ultrafilter.of f,?_,?_,?_,?_⟩
  · intro s hs
    apply Ultrafilter.of_le f
    refine ⟨Set.univ,univ_mem,1,?_⟩
    filter_upwards [hs] with y hy
    exact ⟨by simp [atIndex],fun _ _ _ _ => hy⟩
  · intro s hs
    apply Ultrafilter.of_le f
    exact ⟨s,hs,1,Eventually.of_forall fun _ => ⟨by simp [atIndex],fun _ hi _ _ => hi⟩⟩
  · apply Ultrafilter.of_le f
    exact ⟨Set.univ,univ_mem,1,Eventually.of_forall fun _ =>
      ⟨by simp [atIndex],fun _ _ he _ => he⟩⟩
  · intro p hp
    apply Ultrafilter.of_le f
    exact ⟨Set.univ,univ_mem,p,hp.mono fun y hy => ⟨hy,fun _ _ _ hn => hn⟩⟩

end Bourgain.Fiber
