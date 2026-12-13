import Bourgain.Bounds

noncomputable section
open scoped ComplexConjugate
namespace Bourgain

def plane : Freq →+ ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, Int.cast_add]; ring

theorem plane_injective : Function.Injective plane := by
  intro x y h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [plane] at hr hi
  ext i
  fin_cases i
  · exact hr
  · exact hi

theorem plane_norm (x : Freq) : plane x * conj (plane x) = (radius x : ℂ) := by
  rw [Complex.mul_conj]
  simp [plane, radius, Complex.normSq_apply, sq]

theorem pair_product {n : ℕ} {x y : Freq} (hx : radius x = n) (hy : radius y = n) :
    (plane x * plane y) * conj (plane (x+y)) = n * plane (x+y) := by
  rw [map_add, map_add]
  have hu := plane_norm x
  have hv := plane_norm y
  rw [hx, Int.cast_natCast] at hu
  rw [hy, Int.cast_natCast] at hv
  linear_combination plane y * hu + plane x * hv

/-- A nonzero sum on a circle determines the unordered pair, including a double root. -/
theorem pair_unique {n : ℕ} {x y z w : Freq}
    (hx : radius x = n) (hy : radius y = n) (hz : radius z = n) (hw : radius w = n)
    (h : x+y = z+w) (hs : x+y ≠ 0) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hn : plane (x+y) ≠ 0 := (map_ne_zero_iff plane plane_injective).mpr hs
  have hp : plane x * plane y = plane z * plane w := by
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hn)
    rw [pair_product hx hy, h, pair_product hz hw]
  have hu := congrArg plane h
  rw [map_add, map_add] at hu
  have hq : (plane x - plane z) * (plane x - plane w) = 0 := by
    linear_combination plane x * hu - hp
  rcases mul_eq_zero.mp hq with e|e
  · obtain rfl := plane_injective (sub_eq_zero.mp e)
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  · obtain rfl := plane_injective (sub_eq_zero.mp e)
    exact Or.inr ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩

variable {ι : Type} {n : ℕ} {v : ι → Freq}

theorem OnCircle.pair_unique (hv : OnCircle n v) {i j k l : ι}
    (h : v i + v j = v k + v l) (hs : v i + v j ≠ 0) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases Bourgain.pair_unique (hv.eq_radius _) (hv.eq_radius _) (hv.eq_radius _)
    (hv.eq_radius _) h hs with ⟨u,w⟩ | ⟨u,w⟩
  · exact .inl ⟨hv.injective u, hv.injective w⟩
  · exact .inr ⟨hv.injective u, hv.injective w⟩

end Bourgain
