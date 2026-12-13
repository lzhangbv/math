import Bourgain.RelativeForms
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

theorem small_mk (u : Ultrafilter (Obs R)) (x : Obs R → QI) :
    Small u (cls u x).rep ↔ Small u x := by
  unfold Small
  apply forall_congr' fun ε => forall_congr' fun hε => ?_
  exact eventually_congr ((eventually_rep_mk u x).mono fun w hw => by rw [hw])

def low (g : Generic u) : Subfield (FieldAt u QI) where
  carrier := {z | Small u z.rep}
  zero_mem' := by
    change Small u (0 : FieldAt u QI).rep
    rw [← map_zero (mk (F := fun _ => QI) (u := u)),small_mk]
    exact fun ε he => Eventually.of_forall fun w => by
      simpa using mul_nonneg he.le (zero_le_one.trans w.P.hH)
  one_mem' := by
    change Small u (1 : FieldAt u QI).rep
    rw [← map_one (mk (F := fun _ => QI) (u := u)),small_mk]
    exact fun ε he => Eventually.of_forall fun w => by
      simpa using mul_nonneg he.le (zero_le_one.trans w.P.hH)
  neg_mem' := by
    intro x hx
    change Small u (-x).rep
    rw [← mk_rep x,← map_neg,small_mk]
    exact fun ε he => (hx ε he).mono fun w hw => by simpa using hw
  inv_mem' := by
    intro x hx
    change Small u (x⁻¹).rep
    rw [← mk_rep x,← mk_inv,small_mk]
    exact fun ε he => (hx ε he).mono fun w hw => by simpa using hw
  mul_mem' := by
    intro x y hx hy
    change Small u (x*y).rep
    rw [← mk_rep x,← mk_rep y,← map_mul,small_mk]
    intro ε he
    filter_upwards [hx (ε/2) (by positivity),hy (ε/2) (by positivity)] with w hw hw'
    exact (height_mul_le _ _).trans (by linarith)
  add_mem' := by
    intro x y hx hy
    change Small u (x+y).rep
    rw [← mk_rep x,← mk_rep y,← map_add,small_mk]
    intro ε he
    filter_upwards [hx (ε/3) (by positivity),hy (ε/3) (by positivity),
      g.scale.eventually (eventually_ge_atTop (Real.log 2 / (ε/3)))] with w hw hw' hm
    have hl := (div_le_iff₀ (show 0 < ε/3 by positivity)).mp hm
    exact (height_add_le _ _).trans (by linarith)

theorem cls_low (g : Generic u) (x : Obs R → QI) : cls u x ∈ low g ↔ Small u x :=
  small_mk u x

theorem low_growth (g : Generic u) {z : FieldAt u QI} (hz : z ∈ low g) :
    z ∈ bddHeight g.scale := mem_bddHeight.mpr (Small.growth hz)

def Eligible (g : Generic u) (x : FieldAt u QI) :=
  x ∈ bddHeight g.scale ∧ Paid u x.rep

theorem eligible_mk (g : Generic u) (x : Obs R → QI) :
    Eligible g (cls u x) ↔ Growth u x ∧ Paid u x := by
  rw [Eligible,← growth_iff g]
  apply and_congr_right
  intro _
  unfold Paid
  apply forall_congr' fun ε => forall_congr' fun he => ?_
  exact eventually_congr ((eventually_rep_mk u x).mono fun w hw => by rw [hw])

theorem eligible_free (g : Generic u) : Eligible g (cls u Obs.free) :=
  (eligible_mk g _).mpr ⟨Growth.free,Paid.free⟩

theorem eligible_tail (g : Generic u) (j : Fin r) :
    Eligible g (cls u (fun w => w.tail j)) :=
  (eligible_mk g _).mpr ⟨Growth.tail j,Paid.tail j⟩

theorem eligible_low (g : Generic u) {z : FieldAt u QI} (hz : z ∈ low g) (hn : z ≠ 0) :
    Eligible g z :=
  ⟨low_growth g hz,Small.paid hz (by rw [cls,mk_rep];exact hn)⟩

end Bourgain.Adelic
