import OAI.NumberTheory.Vojta.Geometry.LogDifferential.FieldTower
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
noncomputable section
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Fields
open Function IntermediateField Module
open scoped Classical
namespace Bourgain.Adelic
variable {K E I J : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Algebra K E]

/-- A basis can be checked in the ambient ultrafield, where all the
relative independence and differential identities are available. -/
theorem descend_basis (z : I → K)
    (hi : LinearIndependent E (fun i => dlog ℚ (algebraMap K E (z i))))
    (hs : ∀ x : K, dlog ℚ (algebraMap K E x) ∈
      Submodule.span E (Set.range (fun i => dlog ℚ (algebraMap K E (z i))))) :
    ∃ b : Basis I K Ω[K⁄ℚ], ∀ i, dlog ℚ (z i) = b i := by
  let D := KaehlerDifferential.map ℚ ℚ K E
  let f := dlog ℚ ∘ z
  have he : D ∘ f = (fun i => dlog ℚ (algebraMap K E (z i))) :=
    funext fun i => map_dlog ℚ E (z i)
  have hl : LinearIndependent K f := (li_map_iff E).mp (he.symm ▸ hi)
  have ht : ⊤ ≤ Submodule.span K (Set.range f) := by
    rw [← span_dlog ℚ,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    by_contra hn
    have hh := (li_map_iff E).mpr (hl.option hn)
    have h' : D (dlog ℚ x) ∉ Submodule.span E (Set.range (D ∘ f)) :=
      (linearIndependent_option.mp hh).2
    rw [he,show D (dlog ℚ x) = _ from map_dlog ℚ E x] at h'
    exact h' (hs x)
  exact ⟨Basis.mk hl ht,fun i => (Basis.mk_apply hl ht i).symm⟩

theorem descend_generators (z : I → E) (y : J → E)
    (hi : LinearIndependent E (dlog ℚ ∘ z))
    (hs : ∀ j, dlog ℚ (y j) ∈ Submodule.span E (Set.range (dlog ℚ ∘ z))) :
    let K := adjoin ℚ (Set.range z ∪ Set.range y)
    ∃ (b : Basis I K Ω[K⁄ℚ]) (w : I → K), (∀ i, dlog ℚ (w i) = b i) ∧
      ∀ i, (w i : E) = z i := by
  let K := adjoin ℚ (Set.range z ∪ Set.range y)
  let w : I → K := fun i => ⟨z i,subset_adjoin ℚ _ (Or.inl ⟨i,rfl⟩)⟩
  have hh : dSpan ℚ (K : Set E) ≤ Submodule.span E (Set.range (dlog ℚ ∘ z)) := by
    rw [dSpan_adjoin,dSpan_le]
    rintro _ (⟨i,rfl⟩|⟨j,rfl⟩)
    · rw [← self_smul_dlog]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · rw [← self_smul_dlog]
      exact Submodule.smul_mem _ _ (hs j)
  have hx (x : K) : dlog ℚ (x : E) ∈ Submodule.span E (Set.range (dlog ℚ ∘ z)) :=
    hh ((dlog_mem_dSpan_iff ℚ).mpr (D_mem_dSpan x.property))
  obtain ⟨b,hb⟩ := descend_basis (E := E) w hi hx
  exact ⟨b,w,hb,fun _ => rfl⟩

theorem descend_coeff [Fintype I] (b : Basis I K Ω[K⁄ℚ]) (z : I → K)
    (hb : ∀ i, dlog ℚ (z i) = b i) (y : K) (c : I → E)
    (he : ∑ i, c i • dlog ℚ (algebraMap K E (z i)) = dlog ℚ (algebraMap K E y)) :
    ∀ i, algebraMap K E (b.repr (dlog ℚ y) i) = c i := by
  let D := KaehlerDifferential.map ℚ ℚ K E
  have h := congrArg D (b.sum_repr (dlog ℚ y))
  simp only [map_sum,map_smul,← hb] at h
  have hi := (li_map_iff E).mpr b.linearIndependent
  intro j
  refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi
    (fun i => algebraMap K E (b.repr (dlog ℚ y) i) - c i) ?_ j)
  simp only [sub_smul,Finset.sum_sub_distrib,Function.comp_apply,← hb,
    IsScalarTower.algebraMap_smul]
  exact sub_eq_zero.mpr (h.trans (by simp [D,map_dlog,he]))

end Bourgain.Adelic
