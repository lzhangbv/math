import Bourgain.Generic

noncomputable section
open Finset Filter Polynomial Function
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain.Fiber
open Ultrafield
variable {I J F : Type} [Field F] {u : Ultrafilter I} {v : Ultrafilter J}
  {a : I → J}

abbrev FieldAt (u : Ultrafilter I) (F : Type) [Field F] := Ultrafield u (fun _ => F)
abbrev cls (u : Ultrafilter I) (x : I → F) : FieldAt u F := mk (u := u) x
abbrev pull (F : Type) [Field F] (ha : Tendsto a u v) : FieldAt v F →+* FieldAt u F :=
  reindex (F := fun _ => F) a ha

def Escapes (u : Ultrafilter I) (a : I → J) (x : I → F) :=
  ∀ f : J → F, ∀ᶠ i in u, x i ≠ f (a i)

theorem enumerate {s : Finset F} {n : ℕ} (h : s.card ≤ n) :
    ∃ f : Fin n → F, ∀ x ∈ s, ∃ j, x = f j := by
  let e : ↥s → Fin n := fun x => Fin.castLE h (s.equivFin x)
  have hi : Injective e := fun _ _ he => s.equivFin.injective (Fin.ext (congrArg (@Fin.val n) he))
  refine ⟨extend e Subtype.val (fun _ => 0),fun x hx => ⟨e ⟨x,hx⟩,?_⟩⟩
  rw [hi.extend_apply]

theorem Escapes.avoids {x : I → F} (h : Escapes u a x)
    (s : J → Finset F) (n : ℕ) (hb : ∀ j, (s j).card ≤ n) :
    ∀ᶠ i in u, x i ∉ s (a i) := by
  choose g hg using fun j => enumerate (hb j)
  have hh : ∀ᶠ i in u, ∀ t : Fin n, x i ≠ g (a i) t :=
    eventually_all.mpr fun t => h (fun j => g j t)
  filter_upwards [hh] with i hi hm
  obtain ⟨t,ht⟩ := hg (a i) _ hm
  exact hi t ht

def pre (F : Type) [Field F] (a : I → J) : (J → F) →+* (I → F) :=
  RingHom.pi fun i => Pi.evalRingHom (fun _ => F) (a i)

theorem eval_pre (p : Polynomial (J → F)) (x : I → F) (i : I) :
    (eval₂ (pre F a) x p) i =
      eval (x i) (p.map (Pi.evalRingHom (fun _ => F) (a i))) := by
  rw [eval_map]
  exact p.hom_eval₂ (pre F a) (Pi.evalRingHom (fun _ => F) i) x

theorem Escapes.transcendental {x : I → F} (h : Escapes u a x) (ha : Tendsto a u v) :
    letI := (pull F ha).toAlgebra
    Transcendental (FieldAt v F) (cls u x) := by
  let := (pull F ha).toAlgebra
  rintro ⟨p,hp,he⟩
  obtain ⟨q,rfl⟩ := Polynomial.map_surjective (mk (u := v) (F := fun _ => F)) mk_surjective p
  let p (j : J) := q.map (Pi.evalRingHom (fun _ => F) j)
  have hn : ∀ᶠ i in u, p (a i) ≠ 0 := by
    have hm := leadingCoeff_ne_zero.mpr hp
    unfold leadingCoeff at hm
    generalize (q.map (mk (u := v) (F := fun _ => F))).natDegree = m at hm
    rw [coeff_map] at hm
    filter_upwards [ha.eventually (mk_ne_zero.mp hm)] with i hi he'
    apply hi
    have e := congrArg (fun r : F[X] => r.coeff m) he'
    simp only [p,coeff_map,coeff_zero] at e
    exact e
  have hr := h.avoids (fun j => (p j).roots.toFinset) q.natDegree (fun j =>
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
  rw [aeval_def,eval₂_map] at he
  have hc : (algebraMap (FieldAt v F) (FieldAt u F)).comp mk =
      (mk (u := u) (F := fun _ => F)).comp (pre F a) := by
    apply RingHom.ext
    exact fun f => reindex_mk a ha f
  rw [hc,← hom_eval₂] at he
  obtain ⟨i,hi,hn',hr'⟩ := ((mk_eq_zero.mp he).and (hn.and hr)).exists
  rw [eval_pre] at hi
  exact hr' (Multiset.mem_toFinset.mpr ((mem_roots hn').mpr hi))

end Bourgain.Fiber
