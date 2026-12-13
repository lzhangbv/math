import Bourgain.Cuts

noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Gauss
variable {n m : ℕ}

theorem complete_div {z : Fin m → GaussianInt} {d : GaussianInt} (hz : ∑ i, z i = 0)
    (i : Fin m) (h : ∀ j, j ≠ i → d ∣ z j) : d ∣ z i := by
  have hv := dvd_sum (s := univ.erase i) (f := z) (a := d) (fun j hj => h j (mem_erase.mp hj).1)
  rw [← neg_eq_iff_add_eq_zero.mpr ((add_sum_erase _ _ (mem_univ i)).trans hz)] at hv
  exact dvd_neg.mp hv

theorem no_singleton (hn : 0 < n) (x : Fin m → Circle n) (hz : ∑ i, point (x i) = 0)
    (o : Circle n) (b : Cut n) (i : Fin m) (hi : b ∈ tests o (x i)) :
    ∃ j, j ≠ i ∧ b ∈ tests o (x j) := by
  by_contra! h
  have he (j) (hj : j ≠ i) : bit b (x j) = bit b o :=
    by_contra fun e => h j hj (mem_filter.mpr ⟨mem_univ _,e⟩)
  apply (mem_filter.mp hi).2
  by_cases hs : Nonempty (Split (pr b))
  · let s := Classical.choice hs
    let Z (i) := emb (point (x i))
    have hz' : ∑ i, Z i = 0 := by unfold Z; rw [← map_sum,hz,map_zero]
    have eq (j) : bit b (x j) ↔ s.π^(b.2.val+1) ∣ Z j := by
      rw [(FiniteMultiplicity.of_prime_left s.prime (nz hn (x j))).pow_dvd_iff_le_multiplicity]
      simp only [bit,level,dite_eq_left hs]
      rfl
    have en (j) : ¬ bit b (x j) ↔
        s.π^(n.factorization (pr b)-b.2.val) ∣ star (Z j) := by
      have hv := norm_val hn s.prime (x j)
      rw [s.natval (prime_pr b) hn] at hv
      rw [(FiniteMultiplicity.of_prime_left s.prime (star_ne_zero.mpr (nz hn (x j)))).pow_dvd_iff_le_multiplicity]
      simp only [bit,level,dite_eq_left hs]
      unfold s at *
      omega
    by_cases ho : bit b o
    · exact propext (iff_of_true ((eq i).mpr (complete_div hz' i
        (fun j hj => (eq j).mp ((he j hj).symm ▸ ho)))) ho)
    · have hb : ∑ j, star (Z j) = 0 := by rw [← star_sum,hz',star_zero]
      exact propext (iff_of_false ((en i).mpr (complete_div hb i
        (fun j hj => (en j).mp (by rw [he j hj]; exact ho)))) ho)
  · simp [bit,level,hs]

end Bourgain.Gauss
