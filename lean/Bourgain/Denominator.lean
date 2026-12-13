import Bourgain.Cover

/-! Elementary reconstruction on a lattice circle. Coordinates of x relative to
o are the real and imaginary parts of x times the conjugate of o, divided by n. -/
noncomputable section
namespace Bourgain

def realCoord (o : Freq) : Freq →+ ℤ where
  toFun x := x 0 * o 0 + x 1 * o 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

def imagCoord (o : Freq) : Freq →+ ℤ where
  toFun x := x 1 * o 0 - x 0 * o 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

theorem coord_norm (x o : Freq) :
    realCoord o x ^ 2 + imagCoord o x ^ 2 = radius x * radius o := by
  simp only [realCoord,imagCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk,radius]
  ring

theorem radius_pos {x : Freq} (hx : x ≠ 0) : 0 < radius x := by
  by_contra! h
  unfold radius at h
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 0)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 0)]
  apply hx
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem denominator_dvd_nat {n : ℕ} (hn : 0 < n) (a b D : ℕ) :
    n / Nat.gcd n (Nat.gcd a b) ∣ D ↔ n ∣ D * a ∧ n ∣ D * b := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_left _ hn),
    mul_comm, ← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
  constructor
  · intro h
    have he := h.trans (Nat.gcd_dvd_right _ _)
    exact ⟨he.trans (Nat.gcd_dvd_left _ _), he.trans (Nat.gcd_dvd_right _ _)⟩
  · rintro ⟨h1,h2⟩
    exact Nat.dvd_gcd (dvd_mul_left _ _) (Nat.dvd_gcd h1 h2)

theorem denominator_dvd {o : Freq} {n : ℕ} (hn : 0 < n) (ho : radius o = n)
    (x : Freq) (D : ℕ) :
    denominator x o ∣ D ↔ (n : ℤ) ∣ D * realCoord o x ∧ (n : ℤ) ∣ D * imagCoord o x := by
  unfold denominator
  simp only [ho,Int.natAbs_natCast]
  rw [denominator_dvd_nat hn, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  rfl

theorem denominator_pos {o : Freq} {n : ℕ} (hn : 0 < n) (ho : radius o = n)
    (x : Freq) : 0 < denominator x o := by
  unfold denominator
  simp only [ho,Int.natAbs_natCast]
  exact Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hn)

/-- If D clears the sum of two points of rational unit norm, then a common
denominator at most 8 D³ clears the first point. The nonzero-sum condition
is essential. The square argument avoids a number-field root-height bound. -/
theorem clear_pair {n D a b c d u v : ℤ} (hn : 0 < n) (hD : 0 < D)
    (ha : a^2 + b^2 = n^2) (hc : c^2 + d^2 = n^2)
    (hs : 0 < (a+c)^2 + (b+d)^2)
    (hu : D*(a+c) = n*u) (hv : D*(b+d) = n*v) :
    ∃ L : ℤ, 0 < L ∧ L ≤ 8*D^3 ∧ n ∣ L*a ∧ n ∣ L*b := by
  let H := u^2+v^2
  let p := u*a+v*b
  let q := u*b-v*a
  have hH : n^2*H = D^2*((a+c)^2+(b+d)^2) := by
    unfold H
    linear_combination -(D*(a+c)+n*u)*hu - (D*(b+d)+n*v)*hv
  have hHpos : 0 < H := pos_of_mul_pos_right (hH.symm ▸ mul_pos (sq_pos_of_pos hD) hs)
    (sq_nonneg _)
  have hHle : H ≤ 4*D^2 := by
    have ht : (a+c)^2 + (b+d)^2 ≤ 4*n^2 := by
      nlinarith [sq_nonneg (a-c),sq_nonneg (b-d)]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    rw [hH]
    exact (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring)
  have hp : 2*D*p = n*H := by
    apply mul_left_cancel₀ hn.ne'
    unfold p H
    linear_combination D^2*ha - D^2*hc + (n*u+D*(a+c)-2*D*a)*hu +
      (n*v+D*(b+d)-2*D*b)*hv
  have hq : n ∣ 2*D*q := by
    apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    refine ⟨4*D^2*H-H^2, ?_⟩
    have hnorm : p^2+q^2 = H*n^2 := by
      unfold p q H
      linear_combination (u^2+v^2)*ha
    linear_combination 4*D^2*hnorm - (2*D*p+n*H)*hp
  obtain ⟨z,hz⟩ := hq
  refine ⟨2*D*H, by positivity, ?_, ⟨u*H-v*z,?_⟩, ⟨v*H+u*z,?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 2*D)).trans_eq (by ring)
  · unfold H p q at *
    linear_combination u*hp-v*hz
  · unfold H p q at *
    linear_combination v*hp+u*hz

open Finset

theorem pair_denominator_le {n D : ℕ} {o x y : Freq}
    (hn : 0 < n) (ho : radius o = n) (hx : radius x = n) (hy : radius y = n)
    (hxy : x+y ≠ 0) (hD : 0 < D) (hd : denominator (x+y) o ∣ D) :
    denominator x o ≤ 8*D^3 := by
  have ha := coord_norm x o
  have hb := coord_norm y o
  rw [hx, ho, ← sq] at ha
  rw [hy, ho, ← sq] at hb
  have hs := coord_norm (x+y) o
  rw [map_add, map_add, ho] at hs
  have hpos := (mul_pos (radius_pos hxy) (by exact_mod_cast hn : 0 < (n : ℤ))).trans_eq hs.symm
  rw [denominator_dvd hn ho, map_add, map_add] at hd
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hd
  obtain ⟨L,hL,hb',hl,hr⟩ := clear_pair (by exact_mod_cast hn : 0 < (n : ℤ))
    (by exact_mod_cast hD : 0 < (D : ℤ)) ha hb hpos hu hv
  have he : (L.natAbs : ℤ) = L := Int.natAbs_of_nonneg hL.le
  have hdv : denominator x o ∣ L.natAbs := by
    rw [denominator_dvd hn ho, he]
    exact ⟨hl,hr⟩
  have hh : 0 < L.natAbs := Int.natAbs_pos.mpr hL.ne'
  apply (Nat.le_of_dvd hh hdv).trans
  rw [← he] at hb'
  exact_mod_cast hb'

theorem clear_tail {n : ℕ} {ι : Type} [Fintype ι] {o x y : Freq} (z : ι → Freq)
    (hn : 0 < n) (ho : radius o = n) (hz : x+y+(∑ i, z i) = 0) :
    denominator (x+y) o ∣ ∏ i, denominator (z i) o := by
  let D := ∏ i, denominator (z i) o
  have hd (i : ι) := (denominator_dvd hn ho (z i) D).mp
    (dvd_prod_of_mem (fun j => denominator (z j) o) (mem_univ i))
  have hc (f : Freq →+ ℤ) (h : ∀ i, (n : ℤ) ∣ (D : ℤ) * f (z i)) :
      (n : ℤ) ∣ (D : ℤ) * f (x+y) := by
    rw [eq_neg_of_add_eq_zero_left hz, map_neg, map_sum, mul_neg, dvd_neg, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => h i
  exact (denominator_dvd hn ho (x+y) D).mpr
    ⟨hc _ (fun i => (hd i).1),hc _ (fun i => (hd i).2)⟩

/-- Explicit reconstruction bound at the same center. Only the two free
points and the center have to satisfy the circle equation in this lemma. -/
theorem reconstruct_height {n : ℕ} {ι : Type} [Fintype ι] {o x y : Freq} (z : ι → Freq)
    (hn : 0 < n) (ho : radius o = n) (hx : radius x = n) (hy : radius y = n)
    (hxy : x+y ≠ 0) (hz : x+y+(∑ i, z i) = 0)
    {R : ℝ} (hR : 1 ≤ R) (ht : ∀ i, circleDistance (z i) o ≤ R) :
    circleDistance x o ≤ (4 + 3 * (Fintype.card ι : ℝ)) * R := by
  let D := ∏ i, denominator (z i) o
  have hD : 0 < D := prod_pos fun i _ => denominator_pos hn ho _
  have hd := pair_denominator_le hn ho hx hy hxy hD (clear_tail z hn ho hz)
  have hh : Real.log (D : ℝ) ≤ (Fintype.card ι : ℝ) * (2*R) := by
    unfold D
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by
      exact_mod_cast (denominator_pos hn ho (z i)).ne')]
    have h (i : ι) (_ : i ∈ univ) :
        Real.log (denominator (z i) o : ℝ) ≤ 2*R := by
      have hs := ht i
      unfold circleDistance at hs
      linarith
    simpa using sum_le_card_nsmul univ _ (2*R) h
  have hp : (0 : ℝ) < denominator x o := by exact_mod_cast denominator_pos hn ho x
  have hl := Real.log_le_log hp (show (denominator x o : ℝ) ≤ 8*(D : ℝ)^3 by exact_mod_cast hd)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  norm_num at hl
  unfold circleDistance
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]

end Bourgain
