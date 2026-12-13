import Bourgain.RowMoments

/-! Connecting an actual collection of normalized rows to the one-condition
estimate. Only membership in a finite cell and injectivity within it matter. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

variable {r n : ℕ} {R : Regime r} {Ω T : Type}

structure RowModel (n : ℕ) (s : Slice R T) (u : Ω → Finset T) (w : T → ℝ) (J : Finset Ω) where
  f : ↥J → Circle n → ℝ
  g : ↥J → Circle n → ℝ
  h : Fin r → Circle n → ℝ
  nf : ∀ j i, 0 ≤ f j i
  ng : ∀ j i, 0 ≤ g j i
  nh : ∀ j i, 0 ≤ h j i
  uf : ∀ j, ∑ i, f j i ^ 2 = 1
  ug : ∀ j, ∑ i, g j i ^ 2 = 1
  uh : ∀ j, ∑ i, h j i ^ 2 = 1
  disjoint : ∀ i j j', f j i ≠ 0 → f j' i ≠ 0 → j = j'
  e : T → (Circle n × Circle n) × (Fin r → Circle n)
  inj : ∀ j ∈ J, Set.InjOn e (u j)
  first : ∀ j ∈ J, ∀ t ∈ u j, point (e t).1.1 = s.x t
  second : ∀ j ∈ J, ∀ t ∈ u j, point (e t).1.2 = s.y t
  tail : ∀ j ∈ J, ∀ t ∈ u j, point ∘ (e t).2 = s.z t
  majorize : ∀ j : ↥J, ∀ t ∈ u j, w t ≤ f j (e t).1.1 * g j (e t).1.2 * tailWeight h (e t).2

theorem Admissible.sum {P : Pool R} {x y : Freq} {z : Fin r → Freq} (h : Admissible P x y z) :
    x + y + (∑ i, z i) = 0 := by
  have he := h.2.1.1
  rw [Fin.sum_univ_succ] at he
  simp only [joinTuple, Fin.cons_zero, Fin.cons_succ] at he
  rw [Fin.sum_univ_succ] at he
  simpa [add_assoc] using he

variable {s : Slice R T} {u : Ω → Finset T} {w : T → ℝ} {J : Finset Ω}

theorem RowModel.dominates (M : RowModel n s u w J)
    (had : ∀ j ∈ J, ∀ t ∈ u j, Admissible s.pool (s.x t) (s.y t) (s.z t))
    (a : FiniteCondition r) :
    (∑ j ∈ J, piece s u w a j) ≤
    matchedMass a point (fun p => ∑ j, M.f j p.1 * M.g j p.2) M.h := by
  let L (j : ↥J) (p : (Circle n × Circle n) × (Fin r → Circle n)) :=
    if matchAt a point p.1 p.2 then M.f j p.1.1 * M.g j p.1.2 * tailWeight M.h p.2 else 0
  have hn (j : ↥J) (p) : 0 ≤ L j p := by
    unfold L
    split
    · exact mul_nonneg (mul_nonneg (M.nf _ _) (M.ng _ _)) (prod_nonneg fun _ _ => M.nh _ _)
    · exact le_rfl
  have hj (j : ↥J) : piece s u w a j.val ≤ ∑ p, L j p := by
    calc
      _ ≤ ∑ t ∈ u j, L j (M.e t) := by
        refine sum_le_sum fun t ht => ?_
        split
        next h =>
          have hm : matchAt a point (M.e t).1 (M.e t).2 := by
            have hsum := (had j j.property t ht).sum
            have htail : tupleSum r point (M.e t).2 = ∑ i, s.z t i :=
              sum_congr rfl fun i _ => congrFun (M.tail j j.property t ht) i
            rw [matchAt,M.first j j.property t ht, M.second j j.property t ht, htail,
              M.tail j j.property t ht]
            exact ⟨hsum,h⟩
          unfold L
          rw [ite_eq_left hm]
          exact M.majorize j t ht
        next => exact hn _ _
      _ = ∑ p ∈ (u j).image M.e, L j p := (sum_image (M.inj j j.property)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => hn j p)
  rw [← sum_coe_sort J (piece s u w a)]
  refine (sum_le_sum fun j _ => hj j).trans_eq ?_
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_
  unfold L
  by_cases he : matchAt a point p x <;> simp [he,Finset.sum_mul]

end Bourgain
