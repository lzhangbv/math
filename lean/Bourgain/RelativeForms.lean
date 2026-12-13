import Bourgain.MovingIndependence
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


theorem base_forms (g : Generic u) {v : Ω[FieldAt u QI⁄ℚ]}
    (hv : dProj (moving g) v = 0) :
    ∃ (B : Type) (_ : Fintype B) (b : B → Pool R → QI) (a : B → FieldAt u QI),
    AlgebraicIndependent ℚ (fun j => cls (u.map Obs.P) (b j)) ∧
    (∀ j, ∃ C : ℝ, ∀ᶠ P : Pool R in u.map Obs.P, height (b j P) ≤ C * P.H) ∧
    ∑ j, a j • dlog ℚ (cls u (b j ∘ Obs.P)) = v := by
  rw [← LinearMap.mem_ker,ker_dProj,← span_dlog_eq] at hv
  obtain ⟨S,hs,hs'⟩ := Submodule.mem_span_finite_of_mem_span hv
  obtain ⟨T,ht,ht',hi⟩ := exists_linearIndependent (FieldAt u QI) (S : Set Ω[FieldAt u QI⁄ℚ])
  let ft : Fintype T := (S.finite_toSet.subset ht).fintype
  have hmem (i : T) : ∃ f : Pool R → QI, Growth u (f ∘ Obs.P) ∧
      dlog ℚ (cls u (f ∘ Obs.P)) = i.val := by
    obtain ⟨x,hx,he⟩ := hs (ht i.property)
    obtain ⟨⟨f,rfl⟩,hf⟩ := (mem_moving g).mp hx
    exact ⟨f,(growth_iff g).mpr hf,he⟩
  choose b hb he using hmem
  have hbi : AlgebraicIndependent ℚ (fun i => cls (u.map Obs.P) (b i)) := by
    apply AlgebraicIndependent.of_comp (pull QI (pool_map u)).toRatAlgHom
    apply li_dlog_iff.mp
    have e : (fun i : T => dlog ℚ (cls u (b i ∘ Obs.P))) = Subtype.val := funext he
    change LinearIndependent (FieldAt u QI) (fun i => dlog ℚ (cls u (b i ∘ Obs.P)))
    rw [e];exact hi
  have hh : Set.range (fun j => dlog ℚ (cls u (b j ∘ Obs.P))) = T := by
    rw [show (fun i : T => dlog ℚ (cls u (b i ∘ Obs.P))) = Subtype.val from funext he]
    exact Subtype.range_coe
  rw [← ht',← hh] at hs'
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (FieldAt u QI)).mp hs'
  exact ⟨T,ft,b,a,hbi,hb,ha⟩

theorem dProj_log (g : Generic u) (z : FieldAt u QI) :
    dProj (moving g) (dlog ℚ z) = dlog (moving g) z := by
  rw [dlog,dlog,map_smul,dProj_D]

/-- The coefficient of the distinguished relative differential in any
independent admissible family has sublinear height. There are no auxiliary
base coordinates, copy data or absolute differential identities in the input. -/
theorem coefficient_small (g : Generic u) {t : Option D → Obs R → QI}
    (hi : AlgebraicIndependent (moving g) (fun i => cls u (t i)))
    (ht : ∀ j, Growth u (t j)) (hp : ∀ j, Paid u (t j))
    (hy : cls u y ≠ 0) (hy' : Growth u y) (hq : Paid u y)
    (c : D → FieldAt u QI)
    (hd : dlog (moving g) (cls u y) =
      (∑ j, c j • dlog (moving g) (cls u (t (some j)))) +
        cls u x • dlog (moving g) (cls u (t none))) :
    Small u x := by
  let v := dlog ℚ (cls u y) - ((∑ j, c j • dlog ℚ (cls u (t (some j)))) +
      cls u x • dlog ℚ (cls u (t none)))
  have hv : dProj (moving g) v = 0 := by
    simp only [v,map_sub,map_sum,map_add,map_smul,dProj_log,hd,sub_self]
  obtain ⟨B,ft,b,a,hbi,hb,ha⟩ := base_forms g hv
  refine relative_derivative g hbi hb (moving_fresh g t ht hi) ht hp hy hy' hq ⟨a,c,?_⟩
  rw [ha]
  unfold v
  abel

end Bourgain.Adelic
