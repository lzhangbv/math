import Bourgain.LowField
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

abbrev Space (g : Generic u) := Ω[FieldAt u QI⁄(moving g)]
abbrev logForm (g : Generic u) : FieldAt u QI → Space g := dlog (moving g)
abbrev Dual (g : Generic u) := Space g →ₗ[FieldAt u QI] FieldAt u QI


theorem coefficient_low (g : Generic u) (t : Option D → FieldAt u QI)
    (ht : ∀ i, Eligible g (t i)) (hi : LinearIndependent (FieldAt u QI) (logForm g ∘ t))
    {z : FieldAt u QI} (hz : Eligible g z) (hn : z ≠ 0)
    (c : D → FieldAt u QI) (a : FieldAt u QI)
    (he : logForm g z = (∑ i, c i • logForm g (t (some i))) + a • logForm g (t none)) :
    a ∈ low g := by
  have hi' : AlgebraicIndependent (moving g) (fun j => cls u (t j).rep) := by
    simp only [cls,mk_rep]; exact li_dlog_iff.mp hi
  refine coefficient_small (x := a.rep) (y := z.rep) g hi'
    (fun j => mem_bddHeight.mp (ht j).1) (fun j => (ht j).2) (by simpa [cls])
    (mem_bddHeight.mp hz.1) hz.2 c ?_
  simpa only [cls,mk_rep] using he

def forms (g : Generic u) : Set (Space g) :=
  logForm g '' {x | Eligible g x ∧ x ≠ 0}

def Respects (g : Generic u) (f : Dual g) := ∀ v ∈ forms g, f v ∈ low g

variable {g : Generic u} {S : Set (Space g)}

theorem span_coeff_low (hs : S ⊆ forms g)
    (hi : LinearIndependent (FieldAt u QI) (Subtype.val : S → Space g))
    (c : Space g → FieldAt u QI) (s : Finset (Space g)) (ht : ↑s ⊆ S)
    (hh : ∑ v ∈ s, c v • v ∈ forms g) (l : Space g) (hl : l ∈ s) : c l ∈ low g := by
  let h : Option ↥(s.erase l) → S :=
    fun o => Option.elim o ⟨l,ht hl⟩ (fun i => ⟨i,ht (mem_erase.mp i.property).2⟩)
  have hin : Injective h := by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((mem_erase.mp j.property).1 (congrArg Subtype.val he).symm).elim
    · exact ((mem_erase.mp i.property).1 (congrArg Subtype.val he)).elim
    · exact congrArg some (Subtype.ext (congrArg (Subtype.val : S → Space g) he))
  have hx (i) : ∃ z, (Eligible g z ∧ z ≠ 0) ∧ logForm g z = (h i).val := hs (h i).property
  choose t hT he using hx
  have hli : LinearIndependent (FieldAt u QI) (logForm g ∘ t) := by
    rw [show logForm g ∘ t = Subtype.val ∘ h from funext he]
    exact hi.comp _ hin
  obtain ⟨z,⟨hz,hn⟩,he'⟩ := hh
  refine coefficient_low g t (fun i => (hT i).1) hli hz hn (fun i => c i.val) _ ?_
  simp only [he,he']
  exact (sum_erase_add _ (fun v => c v • v) hl).symm.trans
    (congrArg (· + c l • l) (sum_coe_sort (s.erase l) (fun v => c v • v)).symm)

theorem respects_of_basis
    (hs : S ⊆ forms g) (he : Submodule.span (FieldAt u QI) S =
      Submodule.span (FieldAt u QI) (forms g))
    (hi : LinearIndependent (FieldAt u QI) (Subtype.val : S → Space g))
    (f : Dual g) (hf : ∀ i : S, f i.val ∈ low g) : Respects g f := by
  intro v hv
  have hh : v ∈ Submodule.span (FieldAt u QI) S := he.symm ▸ Submodule.subset_span hv
  obtain ⟨c,s,ht,_,hc⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hh
  rw [← hc,map_sum]
  refine sum_mem fun i h => ?_
  rw [map_smul,smul_eq_mul]
  exact (low g).mul_mem (span_coeff_low hs hi c s ht (hc.symm ▸ hv) i h) (hf ⟨_,ht h⟩)

/-- The relative linear forms whose logarithmic coefficients preserve
sublinear height separate every pair of distinct differential vectors. -/
theorem separate_forms (g : Generic u) (v : Space g)
    (h : ∀ f : Dual g, Respects g f → f v = 0) : v = 0 := by
  have hh : v ∈ Submodule.span (FieldAt u QI) (forms g) := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f hf
    apply h f
    intro x hx
    rw [(Submodule.mem_dualAnnihilator f).mp hf x (Submodule.subset_span hx)]
    exact zero_mem _
  obtain ⟨S,hs,he,hi⟩ := exists_linearIndependent (FieldAt u QI) (forms g)
  rw [← he] at hh
  obtain ⟨c,s,ht,_,hc⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hh
  rw [← hc]
  refine sum_eq_zero fun i hmem => ?_
  obtain ⟨f,hf⟩ := li_iff_dual.mp hi (fun j => if j.val = i then 1 else 0)
  have hf' := respects_of_basis hs he hi f (fun j => by
    rw [hf];split <;> simp)
  have h0 := h f hf'
  rw [← hc,map_sum,sum_eq_single_of_mem i hmem] at h0
  · have hh' : f i = 1 := (hf ⟨i,ht hmem⟩).trans (ite_eq_left rfl)
    rw [map_smul,hh',smul_eq_mul,mul_one] at h0
    rw [h0,zero_smul]
  · intro j hj hji
    have hh' : f j = 0 := (hf ⟨j,ht hj⟩).trans (ite_eq_right hji)
    rw [map_smul,hh',smul_zero]

end Bourgain.Adelic
