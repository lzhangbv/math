import Bourgain.FiberJoin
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

theorem Fresh.tower {Z τ : Type} {z : Ultrafilter Z} {c : Z → Y}
    {s : τ → Y → F} {t' : σ → Z → F} (hb : Tendsto b w v) (hc : Tendsto c z w)
    (h : Fresh w v b s) (h' : Fresh z w c t') :
    Fresh z v (b ∘ c) (Sum.elim t' (fun l => s l ∘ c)) := by
  let := (pull F hb).toAlgebra
  let := (pull F hc).toAlgebra
  let := (pull F (hb.comp hc)).toAlgebra
  have : IsScalarTower (FieldAt v F) (FieldAt w F) (FieldAt z F) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    obtain ⟨x,rfl⟩ := mk_surjective x
    rfl
  have hh := (fresh_iff hb).mp h
  have hh' := (fresh_iff hc).mp h'
  apply (fresh_iff (hb.comp hc)).mpr
  have e : (fun k => cls z (Sum.elim t' (fun l => s l ∘ c) k)) =
      Sum.elim (fun k => cls z (t' k))
        (algebraMap (FieldAt w F) (FieldAt z F) ∘ (fun l => cls w (s l))) := by
    funext k
    cases k <;> rfl
  rw [e]
  exact hh.sumElim_comp hh'

theorem Fresh.comp {τ : Type} (h : Fresh u v a t) (ha : Tendsto a u v)
    (f : τ → σ) (hf : Injective f) : Fresh u v a (t ∘ f) := by
  let := (pull F ha).toAlgebra
  exact (fresh_iff ha).mpr (((fresh_iff ha).mp h).comp f hf)

def headTail {N : ℕ} (p : Fin (N+1) × σ) : σ ⊕ (Fin N × σ) :=
  Fin.cases (.inl p.2) (fun j => .inr (j,p.2)) p.1

theorem headTail_injective (N : ℕ) :
    Injective (headTail (σ := σ) (N := N)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [headTail]

/-- N copies have the prescribed marginal ultrafilter, lie over the same
base point almost everywhere and are jointly independent over all sequences
from the base. No genericity assumptions on the specialized fibers. -/
theorem Fresh.power (ht : Fresh u v a t) (ha : Tendsto a u v) (N : ℕ) :
    ∃ (Y : Type) (w : Ultrafilter Y) (b : Y → J) (π : Fin N → Y → I),
      Tendsto b w v ∧ (∀ j, Tendsto (π j) w u) ∧
      (∀ᶠ y in w, ∀ j, b y = a (π j y)) ∧
      Fresh w v b (fun k : Fin N × σ => t k.2 ∘ π k.1) := by
  induction N with
  | zero =>
    refine ⟨I,u,a,fun _ => id,ha,fun _ => tendsto_id,
      Eventually.of_forall (fun _ _ => rfl),?_⟩
    let := (pull F ha).toAlgebra
    apply (fresh_iff ha).mpr
    exact algebraicIndependent_empty_type_iff.mpr (pull F ha).injective
  | succ N ih =>
    obtain ⟨Y,w,b,π,hb,hπ,he,hf⟩ := ih
    obtain ⟨z,hz,hz',he',hf'⟩ := ht.join ha hb
    let g : Fin (N+1) → Y × I → I := Fin.cases Prod.snd (fun j => π j ∘ Prod.fst)
    refine ⟨Y × I,z,b ∘ Prod.fst,g,hb.comp hz,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hz'
      | succ j => exact (hπ j).comp hz
    · filter_upwards [hz.eventually he,he'] with p hp hp' j
      cases j using Fin.cases with
      | zero => exact hp'
      | succ j => exact hp j
    · have hh := Fresh.tower hb hz hf hf'
      have hh' := hh.comp (hb.comp hz) _ (headTail_injective N)
      have eq : (fun k : Fin (N+1) × σ => t k.2 ∘ g k.1) =
          (Sum.elim (fun l p => t l (Prod.snd p))
            (fun k : Fin N × σ => (t k.2 ∘ π k.1) ∘ Prod.fst)) ∘ headTail := by
        funext k
        obtain ⟨j,l⟩ := k
        cases j using Fin.cases <;> rfl
      rw [eq]
      exact hh'

end Bourgain.Fiber
