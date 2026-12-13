import Bourgain.Push
import Bourgain.Window

noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {r m n : ℕ}

theorem Nondegenerate.permute {x : Fin m → Freq} (hx : Nondegenerate x)
    (σ : Equiv.Perm (Fin m)) : Nondegenerate (x ∘ σ) := by
  refine ⟨(Equiv.sum_comp σ x).trans hx.1,?_⟩
  intro s hs hne
  have h := hx.2 (s.map σ.toEmbedding) hs.map (fun he =>
    hne (map_injective σ.toEmbedding (he.trans (map_univ_equiv σ).symm)))
  rw [sum_map] at h
  exact h

def first (σ : Equiv.Perm (Fin (r+2))) := σ 0
def second (σ : Equiv.Perm (Fin (r+2))) := σ (Fin.succ 0)
def rest (σ : Equiv.Perm (Fin (r+2))) (i : Fin r) := σ i.succ.succ

theorem rest_inj (σ : Equiv.Perm (Fin (r+2))) : Function.Injective (rest σ) :=
  fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ (σ.injective h))

theorem rest_sum (σ : Equiv.Perm (Fin (r+2))) (f : Fin (r+2) → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (rest σ i) ≤ ∑ j, f j := by
  rw [← Equiv.sum_comp σ f,Fin.sum_univ_succ,Fin.sum_univ_succ]
  exact le_add_of_nonneg_of_le (hf _) (le_add_of_nonneg_left (hf _))

theorem recombine {α : Type} (σ : Equiv.Perm (Fin (r+2))) (x : Fin (r+2) → α) :
    Fin.cons (α := fun _ => α) (x (first σ))
      (Fin.cons (α := fun _ => α) (x (second σ)) (x ∘ rest σ)) = x ∘ σ := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun _ => rfl) j

def reorder {α : Type} (σ : Equiv.Perm (Fin (r+2))) (x : Fin (r+2) → α) :=
  ((x (first σ),x (second σ)),x ∘ rest σ)

theorem reorder_inj {α : Type} (σ : Equiv.Perm (Fin (r+2))) :
    Function.Injective (reorder (α := α) σ) := by
  intro x y h
  simp only [reorder,Prod.mk.injEq] at h
  have he : x ∘ σ = y ∘ σ := by
    rw [← recombine σ x,← recombine σ y,h.1.1,h.1.2,h.2]
  exact funext fun i => by simpa using congrFun he (σ.symm i)

theorem reorder_prod (σ : Equiv.Perm (Fin (r+2))) (f : Fin (r+2) → ℝ) :
    (∏ i, f i) = f (first σ) * f (second σ) * ∏ j, f (rest σ j) := by
  rw [← Equiv.prod_comp σ f,Fin.prod_univ_succ,Fin.prod_univ_succ,← mul_assoc]
  rfl

namespace Pattern

theorem exists_order (e : Coord (r+2)) : ∃ σ : Equiv.Perm (Fin (r+2)),
    e ∉ high (r+2) → first σ ∈ e.val ∧ ∀ i, rest σ i ∉ e.val := by
  by_cases he : e ∈ high (r+2)
  · exact ⟨Equiv.refl _,fun h => False.elim (h he)⟩
  obtain ⟨i,j,hij,h⟩ := pair he
  let a := Equiv.swap (0 : Fin (r+2)) i
  let b := Equiv.swap (Fin.succ (0 : Fin (r+1))) (a.symm j)
  have ha : a 0 = i := Equiv.swap_apply_left _ _
  have hb : b 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (by
    intro hh
    exact hij (ha.symm.trans ((congrArg a hh).trans (a.apply_symm_apply _))))
  let σ := b.trans a
  have h0 : σ 0 = i := (congrArg a hb).trans ha
  have h1 : σ (Fin.succ 0) = j :=
    (congrArg a (Equiv.swap_apply_left _ _)).trans (a.apply_symm_apply _)
  refine ⟨σ,fun _ => ⟨by simp [first,h0,h],fun l => ?_⟩⟩
  rw [h,← h0,← h1]
  simp only [rest,mem_insert,mem_singleton,σ.injective.eq_iff]
  exact fun h => h.elim (Fin.succ_ne_zero _) (fun hh => Fin.succ_ne_zero _ (Fin.succ_injective _ hh))

def order (e : Coord (r+2)) := (exists_order e).choose

theorem order_ok {e : Coord (r+2)} (he : e ∉ high (r+2)) :
    first (order e) ∈ e.val ∧ ∀ i, rest (order e) i ∉ e.val :=
  (exists_order e).choose_spec he

end Pattern
end Bourgain
