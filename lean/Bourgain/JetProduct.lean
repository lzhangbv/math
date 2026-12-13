import Bourgain.JetValuation
noncomputable section
open Finset Function
open scoped Classical
namespace Bourgain.Jets
variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero E]
  (A : Type) [Field A] [Algebra A E] (D : Derivation k E E) {x y : E}

/-- If the derivative orbits of both factors span finite-dimensional spaces,
and every derivative of the product belongs to the ground field, the
logarithmic derivative of each nonzero factor is algebraic there. -/
theorem algebraic_log (hx : x ≠ 0) (hy : y ≠ 0)
    (fx : (Submodule.span A (Set.range fun i : ℕ => D^[i] x)).FG)
    (fy : (Submodule.span A (Set.range fun i : ℕ => D^[i] y)).FG)
    (hp : ∀ i : ℕ, D^[i] (x*y) ∈ (algebraMap A E).range) :
    IsAlgebraic A (D x / x) := by
  apply IsIntegral.isAlgebraic
  apply OAI.NumberTheory.Vojta.isIntegral_of_mem_valuationSubrings
  intro O ho
  let v := O.valuation
  obtain ⟨n,hn,hn'⟩ := first_max O ho _ fx
  obtain ⟨m,hm,hm'⟩ := first_max O ho _ fy
  have px : 0 < v x := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hx)
  have py : 0 < v y := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hy)
  have pn : 0 < v (D^[n] x) := px.trans_le (hn 0)
  have pm : 0 < v (D^[m] y) := py.trans_le (hm 0)
  let T := fun p : ℕ × ℕ => (n+m).choose p.1 • (D^[p.1] x * D^[p.2] y)
  have ht (i j : ℕ) (h : i+j=n+m) :
      v (T (i,j)) = v (D^[i] x) * v (D^[j] y) := by
    have hc : ((n+m).choose i : E) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    unfold T
    dsimp only
    rw [nsmul_eq_mul,map_mul,map_mul,
      show v ((n+m).choose i : E) = 1 from
        trivial_on O ho ⟨((n+m).choose i : A),by simp⟩ hc,one_mul]
  have e : v (D^[n+m] (x*y)) = v (D^[n] x) * v (D^[m] y) := by
    rw [higher,← ht n m rfl]
    refine v.map_sum_eq_of_lt (f := T) (mem_antidiagonal.mpr rfl) ?_
    rintro ⟨i,j⟩ hij
    obtain ⟨hij,hne⟩ := mem_sdiff.mp hij
    have h := mem_antidiagonal.mp hij
    simp only [mem_singleton,Prod.mk.injEq] at hne
    rw [ht i j h, ht n m rfl]
    by_cases h' : i < n
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm j) zero_le)
        (mul_lt_mul_of_pos_right (hn' i h') pm)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hn i) zero_le)
        (mul_lt_mul_of_pos_left (hm' j (by omega)) pn)
  have he : v x * v y = 1 := by
    rw [← map_mul]
    exact trivial_on O ho (hp 0) (mul_ne_zero hx hy)
  have hb : v (D^[n+m] (x*y)) ≤ 1 := by
    obtain ⟨a,ha⟩ := hp (n+m)
    rw [← ha]; exact (O.valuation_le_one_iff _).mpr (ho a)
  apply (O.valuation_le_one_iff _).mp
  rw [map_div₀,div_le_one₀ px,← mul_le_mul_iff_left₀ py,he]
  rw [e] at hb
  exact le_trans (mul_le_mul (hn 1) (hm 0) zero_le zero_le) hb

end Bourgain.Jets
