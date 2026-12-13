import Bourgain.Incidence

noncomputable section
open Finset
open scoped Classical
namespace Bourgain

namespace Law
variable {T Ω L : Type} [Fintype T] [Fintype Ω]
  (P : Law T) (g : T → Ω) (sur : Function.Surjective g)
def push (sur : Function.Surjective g) : Law Ω where
  p x := ∑ t ∈ univ.filter (fun t => g t = x), P.p t
  pos x := by
    obtain ⟨t,rfl⟩ := sur x
    exact sum_pos (fun i _ => P.pos i) ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  total := (sum_fiberwise univ g P.p).trans P.total

theorem push_sum (f : Ω → ℝ) :
    ∑ x, (P.push g sur).p x * f x = ∑ t, P.p t * f (g t) := by
  unfold push
  simp only [sum_mul]
  refine Eq.trans ?_ (sum_fiberwise univ g (fun t => P.p t * f (g t)))
  refine sum_congr rfl fun x _ => sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2]

theorem push_mass (f : Ω → L) (l : L) :
    (P.push g sur).labelMass f l = P.labelMass (f ∘ g) l := by
  simpa only [labelMass,sum_filter,mul_ite,mul_one,mul_zero,Function.comp_apply]
    using P.push_sum g sur (fun x => if f x = l then 1 else 0)

theorem push_entropy (f : Ω → L) :
    (P.push g sur).labelEntropy f = P.labelEntropy (f ∘ g) := by
  unfold labelEntropy
  simp_rw [P.push_mass g sur f]
  exact P.push_sum g sur _

end Law

namespace Pattern
variable {m : ℕ} {B T : Type} [Fintype T]
variable (t : Fin m → T → Finset B)
abbrev Joint := ↥(univ.image fun x i => t i x)

def project (x : T) : Joint t := ⟨fun i => t i x, mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

def read (i : Fin m) (w : Joint t) := w.val i

theorem onto : Function.Surjective (project t) := by
  intro w
  obtain ⟨x,_,h⟩ := mem_image.mp w.property
  exact ⟨x,Subtype.ext h⟩

theorem read_paired (hp : Paired t) : Paired (read t) := by
  intro i w
  obtain ⟨x,rfl⟩ := onto t w
  exact hp i x

theorem read_inj [Fintype B] (hp : Paired t) : Function.Injective (data (read t)) :=
  injective _ (read_paired t hp) (fun _ _ h => Subtype.ext h)

def charge (P : Law T) := ∑ i, ∑ x, P.p x * ((t i x).card : ℝ)

theorem charge_nn (P : Law T) : 0 ≤ charge t P :=
  sum_nonneg fun _ _ => sum_nonneg fun x _ => mul_nonneg (P.pos x).le (Nat.cast_nonneg _)

theorem tax_total (P : Law T) :
    (∑ i, ∑ w, (P.push (project t) (onto t)).p w *
        (rate m * ((read t i w).card : ℝ))) ≤ 2 * rate m * charge t P := by
  calc
    _ = rate m * charge t P := by
      unfold charge
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [P.push_sum,mul_sum]
      exact sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ ≤ _ := by linarith [mul_nonneg (rate_nn m) (charge_nn t P)]

theorem entropy_total (P : Law T) :
    (∑ i, (P.push (project t) (onto t)).labelEntropy (read t i)) =
      ∑ i, P.labelEntropy (t i) := by
  refine sum_congr rfl fun i _ => ?_
  rw [Law.push_entropy]
  rfl

end Pattern
end Bourgain
