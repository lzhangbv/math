import Bourgain.PoolElimination
import Bourgain.UltraChart
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open MvPolynomial


def moving (g : Generic u) : IntermediateField ℚ (FieldAt u QI) :=
  (pull QI (pool_map u)).toRatAlgHom.fieldRange ⊓ boundedField g.scale QI

theorem mem_moving (g : Generic u) {z : FieldAt u QI} :
    z ∈ moving g ↔ (∃ a : Pool R → QI, cls u (a ∘ Obs.P) = z) ∧ z ∈ bddHeight g.scale := by
  constructor
  · rintro ⟨h,h'⟩
    obtain ⟨a,ha⟩ := AlgHom.mem_fieldRange.mp h
    obtain ⟨a,rfl⟩ := mk_surjective a
    exact ⟨⟨a,ha⟩,h'⟩
  · rintro ⟨⟨a,rfl⟩,h⟩
    exact ⟨AlgHom.mem_fieldRange.mpr ⟨cls (u.map Obs.P) a,rfl⟩,h⟩

theorem cls_sum (u : Ultrafilter (Obs R)) (s : Finset I) (a : I → Pool R → QI)
    (f : I → Obs R → QI) :
    cls u (fun w => ∑ i ∈ s, a i w.P * f i w) =
      ∑ i ∈ s, cls u (a i ∘ Obs.P) * cls u (f i) := by
  have e : (fun w : Obs R => ∑ i ∈ s, a i w.P * f i w) =
      ∑ i ∈ s, (a i ∘ Obs.P) * f i := by
    funext w
    rw [Finset.sum_apply]
    rfl
  rw [e]
  simp only [cls,map_sum,map_mul]

theorem moving_solution (g : Generic u) (s : Finset I) (f : I → FieldAt u QI)
    (z : FieldAt u QI) (a : I → FieldAt (u.map Obs.P) QI)
    (hf : ∀ i ∈ s, f i ∈ bddHeight g.scale) (hz : z ∈ bddHeight g.scale)
    (he : ∑ i ∈ s, pull QI (pool_map u) (a i) * f i = z) :
    ∃ b : I → moving g, ∑ i ∈ s, (b i : FieldAt u QI) * f i = z := by
  have hh : ∀ᶠ w : Obs R in u, ∑ i ∈ s, (a i).rep w.P * (f i).rep w = z.rep w := by
    apply (mk_eq_mk (x := fun w : Obs R => ∑ i ∈ s, (a i).rep w.P * (f i).rep w)
      (y := z.rep)).mp
    rw [show (mk _ : FieldAt u QI) = _ from cls_sum u s (fun i => (a i).rep) (fun i => (f i).rep),
      mk_rep,← he]
    refine sum_congr rfl fun i _ => ?_
    rw [show cls u (f i).rep = f i from mk_rep _]
    change pull QI (pool_map u) (mk (a i).rep) * _ = _
    rw [mk_rep]
  obtain ⟨b,hb,hb'⟩ := bounded_solution g s (fun i => (f i).rep) z.rep (fun i => (a i).rep)
    (fun i hi => mem_bddHeight.mp (hf i hi)) (mem_bddHeight.mp hz) hh
  have hmem (i) (hi : i ∈ s) : cls u (b i ∘ Obs.P) ∈ moving g :=
    (mem_moving g).mpr ⟨⟨b i,rfl⟩,(growth_iff g).mp (hb i hi)⟩
  let B (i : I) : moving g := if hi : i ∈ s then ⟨_,hmem i hi⟩ else 0
  have he' : cls u (fun w => ∑ i ∈ s, b i w.P * (f i).rep w) = z :=
    (mk_eq_mk.mpr hb').trans (mk_rep _)
  rw [cls_sum u s b (fun i => (f i).rep)] at he'
  refine ⟨B,(sum_congr rfl ?_).trans he'⟩
  intro i hi
  simp [B,hi,cls]

end Bourgain.Adelic
