import Bourgain.CopiedCost
import Bourgain.UltraChart
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r N : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)}
  {B D Y : Type} [Fintype B] [Fintype D] {v : Ultrafilter Y}
  {g : Y → Pool R} {π : Fin N → Y → Obs R}
  {b : B → Pool R → QI} {t : Option D → Obs R → QI} {x y : Obs R → QI}

theorem GenericPool (h : Generic u) :
    Tendsto (fun P : Pool R => P.H) (↑(u.map Obs.P) : Filter _) atTop :=
  (tendsto_map'_iff).mpr h.scale

theorem Growth.free : Growth u Obs.free :=
  ⟨R.C,Eventually.of_forall Obs.free_bound⟩

theorem Growth.tail (i : Fin r) : Growth u (fun w => w.tail i) :=
  ⟨R.C,Eventually.of_forall fun w => w.tail_bound i⟩

theorem Paid.free : Paid u Obs.free := Paid.of_unit Obs.unit_free

theorem Paid.tail (i : Fin r) : Paid u (fun w => w.tail i) :=
  Paid.of_unit fun w => w.unit_tail i

set_option maxHeartbeats 1400000 in
/-- Relative logarithmic derivative estimate. The tuple t includes
one distinguished variable (none). The other variables, as well as y,
may use the tail primes and additional primes of sublinear total cost.
The cost of the base is unrestricted up to a fixed multiple of H. -/
theorem relative_derivative (h : Generic u)
    (hb : AlgebraicIndependent ℚ (fun j => cls (u.map Obs.P) (b j)))
    (hb' : ∀ j, ∃ C : ℝ, ∀ᶠ P : Pool R in u.map Obs.P, height (b j P) ≤ C * P.H)
    (ht : Fresh u (u.map Obs.P) Obs.P t)
    (ht' : ∀ j, Growth u (t j)) (hp : ∀ j, Paid u (t j))
    (hy : cls u y ≠ 0) (hy' : Growth u y) (hq : Paid u y)
    (hrel : LogRelation u b t y x) : Small u x := by
  intro δ hδ
  by_contra he
  have hx := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  have hn : ∀ᶠ w in u, x w ≠ 0 := by
    filter_upwards [hx] with w hw h0
    apply hw
    rw [h0,height_zero]
    exact mul_nonneg hδ.le (zero_le_one.trans w.P.hH)
  obtain ⟨C,hC⟩ := bounded_support (u := u) b hb.ne_zero hb'
  obtain ⟨s,N,hN⟩ := replication_parameters R (C+1) hδ
  obtain ⟨Y,v,g,π,hg,hπ,hgπ,hf⟩ := ht.power (pool_map u) N
  have hH : Tendsto (fun i => (g i).H) v atTop := (GenericPool h).comp hg
  have hz := growth_rows (b := b) hH hg hπ hgπ hb' ht'
  have hi := rows_independent hg hb hf
  have hd := hrel.copy hπ hgπ
  have hu := cost_rows s hg hπ hgπ hC hp hq
  have hc := ultra_chart g hH (rows b t g π) (fun j => y ∘ π j) (fun j => x ∘ π j)
    hz (hy'.copy hH hπ hgπ) hi
    (fun j => mk_ne_zero.mpr ((hπ j).eventually (mk_ne_zero.mp hy)))
    (fun j => mk_ne_zero.mpr ((hπ j).eventually hn))
    hd s (C+1) δ hN hu
  obtain ⟨i,⟨j,hj⟩,he',hi'⟩ := (hc.and (hgπ.and
    (eventually_all.mpr fun j => (hπ j).eventually hx))).exists
  rw [he' j] at hj
  exact hi' j hj.le

end Bourgain.Adelic
