import Bourgain.SeparatingForms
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


theorem constant_of_algebraic (g : Generic u) {z : FieldAt u QI}
    (hz : z ∈ bddHeight g.scale) (ha : IsAlgebraic (moving g) z) : z ∈ moving g := by
  refine (mem_moving g).mpr ⟨?_,hz⟩
  by_contra! hx
  have hh : Escapes u Obs.P z.rep := by
    intro f
    exact mk_ne_mk.mp (show cls u z.rep ≠ cls u (f ∘ Obs.P) by
      rw [cls,mk_rep]; exact (hx f).symm)
  let φ := pull QI (pool_map u)
  let A := FieldAt (u.map Obs.P) QI
  let := φ.toAlgebra
  let e := AlgEquiv.ofInjectiveField φ.toRatAlgHom
  let b : moving g → A := fun t => e.symm ⟨t.val,t.property.1⟩
  have he (t : moving g) : φ (b t) = t.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨t.val,t.property.1⟩)
  let ι : moving g →+* A := {
    toFun := b
    map_zero' := φ.injective (by rw [he,map_zero];rfl)
    map_one' := φ.injective (by rw [he,map_one];rfl)
    map_add' := fun a b' => φ.injective (by rw [he,map_add,he,he];rfl)
    map_mul' := fun a b' => φ.injective (by rw [he,map_mul,he,he];rfl) }
  let := ι.toAlgebra
  have : IsScalarTower (moving g) A (FieldAt u QI) :=
    IsScalarTower.of_algebraMap_eq fun t => (he t).symm
  have ht := hh.transcendental (pool_map u)
  rw [cls,mk_rep] at ht
  exact ht (ha.tower_top A)

theorem moving_of_zero (g : Generic u) {z : FieldAt u QI}
    (hz : z ∈ bddHeight g.scale) (hd : logForm g z = 0) : z ∈ moving g := by
  apply constant_of_algebraic g hz
  apply D_eq_zero.mp
  rw [← self_smul_dlog,show dlog (moving g) z = 0 from hd,smul_zero]

theorem constant_of_respects (g : Generic u) {z : FieldAt u QI}
    (hz : z ∈ bddHeight g.scale) (hd : ∀ f, Respects g f → f (logForm g z) = 0) :
    z ∈ moving g :=
  moving_of_zero g hz (separate_forms g _ hd)

theorem Respects.log {g : Generic u} {f : Dual g} (hf : Respects g f)
    {z : FieldAt u QI} (hz : Eligible g z) (hn : z ≠ 0) :
    f (logForm g z) ∈ low g := hf _ ⟨z,⟨hz,hn⟩,rfl⟩

theorem Respects.closed {g : Generic u} {f : Dual g} (hf : Respects g f)
    {z : FieldAt u QI} (hz : z ∈ low g) :
    f (KaehlerDifferential.D (moving g) (FieldAt u QI) z) ∈ low g := by
  by_cases hn : z = 0
  · simp [hn]
  rw [← self_smul_dlog,map_smul,smul_eq_mul]
  exact (low g).mul_mem hz (hf.log (eligible_low g hz hn) hn)

end Bourgain.Adelic
