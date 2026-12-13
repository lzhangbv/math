import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import Bourgain.Separation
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
variable {g : Generic u} {s : Finset I} {z : I → FieldAt u QI}

open Polynomial

/-- A common degree bound suffices even when specialization drops degree. -/
theorem root_bound {p : QI[X]} {a : QI} {n : ℕ}
    (hp : p ≠ 0) (ha : p.IsRoot a) (hd : p.natDegree ≤ n) :
    height a ≤ Real.log 2 + ∑ i : Fin (n+2), height (p.coeff i) := by
  refine (height_root_le hp ha).trans (add_le_add le_rfl
    ((projectiveHeight_le_affineHeight _).trans (le_trans ?_
      (affineHeight_le_sum (fun i : Fin (n+2) => p.coeff i)))))
  apply affineHeight_mono (Set.finite_range _)
  rintro _ ⟨i,rfl⟩
  by_cases hi : i < n+2
  · exact ⟨⟨i,hi⟩,rfl⟩
  · refine ⟨⟨n+1,by omega⟩,?_⟩
    change p.coeff (n+1) = p.coeff i
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem low_of_alg {F : Type} [Field F] [Algebra F (FieldAt u QI)] {a : FieldAt u QI}
    (hf : ∀ c : F, algebraMap F (FieldAt u QI) c ∈ low g) (ha : IsAlgebraic F a) :
    a ∈ low g := by
  obtain ⟨p,hp,he⟩ := ha
  let f := algebraMap F (FieldAt u QI)
  let M := mk (u := u) (F := fun _ => QI)
  obtain ⟨q,hq⟩ := Polynomial.map_surjective M mk_surjective (p.map f)
  let Q (w : Obs R) := q.map (Pi.evalRingHom (fun _ => QI) w)
  have hc (i : ℕ) : Small u (fun w => (Q w).coeff i) := by
    apply (cls_low g _).mp
    have e : cls u (fun w => (Q w).coeff i) = f (p.coeff i) := by
      simp only [Q,coeff_map]
      change M (q.coeff i) = _
      rw [← coeff_map,hq,coeff_map]
    rw [e]; exact hf _
  have hn : ∀ᶠ w in u, Q w ≠ 0 := by
    have hne : M (q.coeff p.natDegree) ≠ 0 := by
      rw [← coeff_map,hq,coeff_map]
      exact (map_ne_zero f).mpr (leadingCoeff_ne_zero.mpr hp)
    filter_upwards [mk_ne_zero.mp hne] with w hw e
    apply hw
    have h := congrArg (fun t : QI[X] => t.coeff p.natDegree) e
    simp only [Q,coeff_map,coeff_zero] at h
    exact h
  have hr : ∀ᶠ w in u, (Q w).IsRoot (a.rep w) := by
    have he' : M (q.eval a.rep) = 0 := by
      rw [← eval_map_apply,hq,show M a.rep = a from mk_rep _,eval_map]
      exact he
    filter_upwards [mk_eq_zero.mp he'] with w hw
    unfold IsRoot Q
    rw [← show (Pi.evalRingHom (fun _ : Obs R => QI) w) a.rep = a.rep w from rfl,
      eval_map_apply]
    exact hw
  change Small u a.rep
  intro ε hε
  let δ : ℝ := (ε/2) / (q.natDegree+2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsum : ∀ᶠ w in u, ∀ i : Fin (q.natDegree+2),
      height ((Q w).coeff i) ≤ δ * w.P.H := eventually_all.mpr fun i => hc i δ hδ
  filter_upwards [hn,hr,hsum,g.scale.eventually
    (eventually_ge_atTop (Real.log 2 / (ε/2)))] with w hw hw' hi hh
  have hl := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp hh
  refine (root_bound hw hw' (n := q.natDegree) natDegree_map_le).trans
    ((add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun i _ => hi i)).trans ?_)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,← mul_assoc,
    show (q.natDegree+2 : ℝ) * δ = ε/2 from mul_div_cancel₀ _ (by positivity)]
  linarith

end Bourgain.Adelic
