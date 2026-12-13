import Bourgain.FiberField

noncomputable section
open Finset Filter Bourgain.Gauss
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain
open Bourgain.Fiber Ultrafield

variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)}

def Obs.label (w : Obs R) := (w.P, alg w.free)

theorem Obs.label_map (u : Ultrafilter (Obs R)) :
    Tendsto (Obs.label (R := R)) (u : Filter _) (↑(u.map Obs.label) : Filter _) := le_rfl

/-- For the generic tuple every separating linear form, divided by the
tail sum, is transcendental over the field of *all* sequences depending
only on the pool and the free ratio. No bound on polynomial degrees is
required to contradict this conclusion. -/
theorem Generic.projection (g : Generic u) (d : Pool R → Direction r) :
    letI := (pull Alg (Obs.label_map u)).toAlgebra
    Transcendental (FieldAt (u.map Obs.label) Alg)
      (cls u (fun w => w.proj (d w.P))) :=
  Escapes.transcendental (fun f => g d fun P t => f (P,t)) (Obs.label_map u)

/-- An algebraic relation over the unrestricted field of functions of
the label suffices. This version removes the numerical Segre degree
calculation from the proof obligation. -/
theorem theoremB_of_projection
    (h : ∀ (r : ℕ) (R : Regime r) (u : Ultrafilter (Obs R)), Generic u →
      ∃ d : Pool R → Direction r,
        letI := (pull Alg (Obs.label_map u)).toAlgebra
        IsAlgebraic (FieldAt (u.map Obs.label) Alg)
          (cls u (fun w => w.proj (d w.P)))) : TheoremB := by
  by_contra he
  obtain ⟨r,R,u,g⟩ := generic_of_failure he
  obtain ⟨d,hd⟩ := h r R u g
  exact g.projection d hd

theorem Generic.tail_bounded (g : Generic u) (j : Fin r) :
    cls u (fun w => w.tail j) ∈ bddHeight g.scale :=
  mk_mem_bddHeight.mpr ⟨R.C,Eventually.of_forall fun w => w.tail_bound j⟩

theorem Generic.free_bounded (g : Generic u) :
    cls u Obs.free ∈ bddHeight g.scale :=
  mk_mem_bddHeight.mpr ⟨R.C,Eventually.of_forall Obs.free_bound⟩

end Bourgain
