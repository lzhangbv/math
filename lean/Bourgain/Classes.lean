import Bourgain.MovingConstants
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

variable {g : Generic u} {a b c d : FieldAt u QI}

/-- A nonzero bounded element with sublinear logarithmic derivatives. -/
structure Regular (g : Generic u) (a : FieldAt u QI) : Prop where
  ne : a ≠ 0
  bounded : a ∈ bddHeight g.scale
  log : ∀ f, Respects g f → f (logForm g a) ∈ low g

def Same (g : Generic u) (a b : FieldAt u QI) :=
  ∃ h ∈ low g, h ≠ 0 ∧ (a/b)*h ∈ moving g


theorem Eligible.regular (ha : Eligible g a) (hn : a ≠ 0) : Regular g a :=
  ⟨hn,ha.1,fun _ hf => hf.log ha hn⟩

theorem Regular.of_low (ha : a ∈ low g) (hn : a ≠ 0) : Regular g a :=
  (eligible_low g ha hn).regular hn

theorem Regular.of_moving (ha : a ∈ moving g) (hn : a ≠ 0) : Regular g a := by
  refine ⟨hn,ha.2,fun f _ => ?_⟩
  have hd : KaehlerDifferential.D (moving g) (FieldAt u QI) a = 0 :=
    (KaehlerDifferential.D (moving g) (FieldAt u QI)).map_algebraMap ⟨a,ha⟩
  simp [logForm,dlog,hd]

theorem Regular.mul (ha : Regular g a) (hb : Regular g b) : Regular g (a*b) := by
  refine ⟨mul_ne_zero ha.ne hb.ne,mul_mem ha.bounded hb.bounded,fun f hf => ?_⟩
  rw [logForm,dlog_mul _ ha.ne hb.ne,map_add]
  exact add_mem (ha.log f hf) (hb.log f hf)

theorem Regular.div (ha : Regular g a) (hb : Regular g b) : Regular g (a/b) := by
  refine ⟨div_ne_zero ha.ne hb.ne,(bddHeight g.scale).div_mem ha.bounded hb.bounded,fun f hf => ?_⟩
  rw [logForm,dlog_div _ ha.ne hb.ne,map_sub]
  exact sub_mem (ha.log f hf) (hb.log f hf)

theorem Regular.relative (ha : Regular g a) (hb : Regular g b)
    (he : ∀ f, Respects g f → f (logForm g a) = f (logForm g b)) :
    a/b ∈ moving g := by
  apply constant_of_respects g (ha.div hb).bounded
  intro f hf
  rw [logForm,dlog_div _ ha.ne hb.ne,map_sub]
  exact sub_eq_zero.mpr (he f hf)

theorem Same.of_moving (h : a/b ∈ moving g) : Same g a b :=
  ⟨1,one_mem _,one_ne_zero,by simpa⟩

theorem Same.cancel_low (h : Same g (c*a) (d*b))
    (hc : c ∈ low g) (hd : d ∈ low g) (hcn : c ≠ 0) (hdn : d ≠ 0) :
    Same g a b := by
  obtain ⟨e,he,hen,hm⟩ := h
  refine ⟨c/d*e,mul_mem ((low g).div_mem hc hd) he,mul_ne_zero (div_ne_zero hcn hdn) hen,?_⟩
  rw [mul_div_mul_comm] at hm
  convert hm using 1
  ring

theorem log_sum_zero {s : Finset I} {z : I → FieldAt u QI}
    (f : Dual g) (h : ∑ i ∈ s, z i = 0) :
    ∑ i ∈ s, f (logForm g (z i)) * z i = 0 := by
  have he (i : I) : f (logForm g (z i)) * z i =
      f (KaehlerDifferential.D (moving g) (FieldAt u QI) (z i)) := by
    rw [← self_smul_dlog,map_smul,smul_eq_mul,mul_comm]
  simp only [he,← map_sum,h,map_zero]

end Bourgain.Adelic
