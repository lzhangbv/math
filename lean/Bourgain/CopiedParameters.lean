import Bourgain.SmallSupport
import Bourgain.DifferentialDescent
import Bourgain.FiberPower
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

def rows (b : B → Pool R → QI) (t : Option D → Obs R → QI)
    (g : Y → Pool R) (π : Fin N → Y → Obs R) :
    (B ⊕ Fin N × D) ⊕ Fin N → Y → QI :=
  Sum.elim (Sum.elim (fun i => b i ∘ g) (fun p => t (some p.2) ∘ π p.1))
    (fun j => t none ∘ π j)

def blocks : (B ⊕ Fin N × D) ⊕ Fin N → (Fin N × Option D) ⊕ B
  | .inl (.inl i) => .inr i
  | .inl (.inr p) => .inl (p.1,some p.2)
  | .inr j => .inl (j,none)

omit [Fintype B] [Fintype D] in
theorem blocks_injective : Injective (blocks (B := B) (D := D) (N := N)) := by
  rintro ((i|⟨j,k⟩)|j) ((i'|⟨j',k'⟩)|j') <;> simp [blocks]

omit [Fintype B] [Fintype D] in
theorem rows_independent
    (hg : Tendsto g v (u.map Obs.P))
    (hb : AlgebraicIndependent ℚ (fun i => cls (u.map Obs.P) (b i)))
    (hf : Fresh v (u.map Obs.P) g (fun p : Fin N × Option D => t p.2 ∘ π p.1)) :
    AlgebraicIndependent ℚ (fun i => cls v (rows b t g π i)) := by
  let := (pull QI hg).toAlgebra
  have hh := hb.sumElim_comp ((fresh_iff hg).mp hf)
  have he := hh.comp _ (blocks_injective (B := B) (D := D) (N := N))
  convert he using 1
  funext i
  rcases i with (i|p)|j <;> rfl

/-- One differential identity, before taking copies. -/
def LogRelation (u : Ultrafilter (Obs R)) (b : B → Pool R → QI)
    (t : Option D → Obs R → QI) (y x : Obs R → QI) : Prop :=
  ∃ (a : B → FieldAt u QI) (c : D → FieldAt u QI),
    dlog ℚ (cls u y) = ((∑ i, a i • dlog ℚ (cls u (b i ∘ Obs.P))) +
      ∑ k, c k • dlog ℚ (cls u (t (some k)))) +
        cls u x • dlog ℚ (cls u (t none))

set_option maxHeartbeats 600000 in
theorem LogRelation.copy (h : LogRelation u b t y x)
    (hπ : ∀ j, Tendsto (π j) v u)
    (he : ∀ᶠ w in v, ∀ j, g w = (π j w).P)
    (j : Fin N) : ∃ c : B ⊕ Fin N × D → FieldAt v QI,
      dlog ℚ (cls v (y ∘ π j)) =
        (∑ l, c l • dlog ℚ (cls v (rows b t g π (.inl l)))) +
          cls v (x ∘ π j) • dlog ℚ (cls v (rows b t g π (.inr j))) := by
  obtain ⟨a,c,hc⟩ := h
  let := (pull QI (hπ j)).toAlgebra
  let φ := algebraMap (FieldAt u QI) (FieldAt v QI)
  have hb (i) : φ (cls u (b i ∘ Obs.P)) = cls v (b i ∘ g) :=
    mk_eq_mk.mpr (he.mono fun w hw => congrArg (b i) (hw j).symm)
  have hφ (f : Obs R → QI) : φ (cls u f) = cls v (f ∘ π j) := rfl
  have hd := congrArg (KaehlerDifferential.map ℚ ℚ (FieldAt u QI) (FieldAt v QI)) hc
  have hs (s : FieldAt u QI) (q : Ω[FieldAt v QI⁄ℚ]) : s • q = φ s • q :=
    (IsScalarTower.algebraMap_smul (FieldAt v QI) s q).symm
  simp only [map_add,map_sum,map_smul,map_dlog,hs] at hd
  refine ⟨Sum.elim (φ ∘ a) (fun p => if p.1 = j then φ (c p.2) else 0),?_⟩
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Sum.elim_inl,Sum.elim_inr,ite_smul,zero_smul,← Finset.ite_sum_zero,
    sum_ite_eq',mem_univ,ite_true,rows,Function.comp_apply]
  dsimp only [φ] at hb hφ
  simp only [hb,hφ] at hd
  exact hd

end Bourgain.Adelic
