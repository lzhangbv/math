import Bourgain.Observation
import Mathlib.LinearAlgebra.Lagrange
noncomputable section
open Finset Filter Bourgain.Gauss Polynomial
open scoped Classical
namespace Bourgain
variable {r : ℕ} {R : Regime r}

def Regime.first (R : Regime r) : Fin r := ⟨0,by have := R.many;omega⟩
def Regime.axis (R : Regime r) : Direction r where
  c i := if i = R.first then 1 else 0
  separated := by
    let j : Fin r := ⟨1,by have := R.many;omega⟩
    have h : j ≠ R.first := fun he => by
      have := congrArg Fin.val he
      exact Nat.one_ne_zero this
    exact ⟨R.first,j,by simp [h]⟩

def Obs.proj (w : Obs R) (d : Direction r) : Alg :=
  (∑ j, d.c j * alg (coord (w.z j))) / -alg (coord (w.x+w.y))

theorem Obs.proj_eq (w : Obs R) (d : Direction r) :
    d.form w.z = -plane (w.x+w.y) * (w.proj d : ℂ) := by
  have h := (map_ne_zero_iff plane plane_injective).mpr w.pair_ne
  have hh := neg_ne_zero.mpr h
  simp [proj,Direction.form] at hh ⊢
  rw [mul_div_cancel₀ _ hh]

def Pool.nodes (P : Pool R) : Finset Alg :=
  (univ : Finset (Circle P.n × Circle P.n)).image fun t =>
    alg (coord (point t.1) / coord (point t.2))

theorem Obs.node_mem (w : Obs R) : alg w.free ∈ w.P.nodes :=
  mem_image.mpr ⟨(⟨w.x,w.hx⟩,⟨w.y,w.hy⟩),mem_univ _,rfl⟩

def Pool.graph (P : Pool R) (d : Direction r) (f : Alg → Alg) : PolynomialCondition r where
  toDirection := d
  Q := X - C (Lagrange.interpolate P.nodes id f)
  positive := (natDegree_X_sub_C _).ge
  degree_le := by
    rw [natDegree_X_sub_C]
    exact Nat.choose_pos (by omega)

/-- Arbitrary interpolation in the T coordinate is allowed. The polynomial
has Y-degree one and its leading coefficient never vanishes. -/
theorem Obs.hits_graph (w : Obs R) (d : Direction r) (f : Alg → Alg)
    (h : w.proj d = f (alg w.free)) : (w.P.graph d f).Hits w.x w.y w.z := by
  let a := (algebraicClosure ℚ ℂ).val.toRingHom
  have he : plane w.x / plane w.y = a (alg w.free) := by
    change _ = (alg w.free : ℂ)
    simp [free]
  have hint := Lagrange.eval_interpolate_at_node f Function.injective_id.injOn w.node_mem
  let q := Lagrange.interpolate w.P.nodes id f
  have hq : eval (alg w.free) q = w.proj d := hint.trans h.symm
  have hs : specialize (w.P.graph d f).Q (plane w.x / plane w.y) =
      X - C (w.proj d : ℂ) := by
    rw [he]
    change (X - C q).map (eval₂RingHom a (a (alg w.free))) = _
    rw [Polynomial.map_sub, Polynomial.map_X,Polynomial.map_C,coe_eval₂RingHom,
      eval₂_at_apply,hq]
    rfl
  refine ⟨w.pair_ne,?_,w.proj d,?_,w.proj_eq d⟩
  · rw [regular,hs]
    change (X - C _ : Polynomial ℂ).coeff (X-C q).natDegree ≠ 0
    simp
  · rw [hs];simp [IsRoot]

end Bourgain
