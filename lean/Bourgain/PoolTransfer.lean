import Bourgain.Denominator

/-! The passage from row-wise exceptional primes to a single pool for the
last m-2 entries. A prime occurring repeatedly is paid for only once. -/
noncomputable section
open Finset
namespace Bourgain

variable {n : ℕ} {x y z : Freq}

theorem denominator_symm (hx : radius x = n) (hy : radius y = n) :
    denominator x y = denominator y x := by
  have hr : x 0 * y 0 + x 1 * y 1 = y 0 * x 0 + y 1 * x 1 := by ring
  have hi : x 1 * y 0 - x 0 * y 1 = -(y 1 * x 0 - y 0 * x 1) := by ring
  simp only [denominator,hx,hy,hr,hi,Int.natAbs_neg]

theorem denominator_triangle (hn : 0 < n) (hy : radius y = n) (hz : radius z = n) (x : Freq) :
    denominator x z ∣ denominator x y * denominator y z := by
  let D : ℤ := denominator x y
  let E : ℤ := denominator y z
  have h1 := (denominator_dvd hn hy x _).mp (dvd_refl _)
  have h2 := (denominator_dvd hn hz y _).mp (dvd_refl _)
  have hR : realCoord y x * realCoord z y - imagCoord y x * imagCoord z y =
      (n : ℤ) * realCoord z x := by
    rw [← hy]
    simp only [realCoord,imagCoord,AddMonoidHom.coe_mk,ZeroHom.coe_mk,radius]
    ring
  have hI : realCoord y x * imagCoord z y + imagCoord y x * realCoord z y =
      (n : ℤ) * imagCoord z x := by
    rw [← hy]
    simp only [realCoord,imagCoord,AddMonoidHom.coe_mk,ZeroHom.coe_mk,radius]
    ring
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [denominator_dvd hn hz, Nat.cast_mul]
  constructor
  · apply Int.dvd_of_mul_dvd_mul_left hn'
    apply (dvd_sub (Int.mul_dvd_mul h1.1 h2.1) (Int.mul_dvd_mul h1.2 h2.2)).trans
    apply dvd_of_eq
    linear_combination D*E*hR
  · apply Int.dvd_of_mul_dvd_mul_left hn'
    apply (dvd_add (Int.mul_dvd_mul h1.1 h2.2) (Int.mul_dvd_mul h1.2 h2.1)).trans
    apply dvd_of_eq
    linear_combination D*E*hI

theorem support_triangle (hn : 0 < n) (hy : radius y = n) (hz : radius z = n) (x : Freq) :
    primeSupport x z ⊆ primeSupport x y ∪ primeSupport y z := by
  have hp := (denominator_pos hn hy x).ne'
  have hq := (denominator_pos hn hz y).ne'
  unfold primeSupport
  rw [← Nat.primeFactors_mul hp hq]
  exact Nat.primeFactors_mono (denominator_triangle hn hy hz x) (mul_ne_zero hp hq)

theorem distance_triangle (hn : 0 < n) (hy : radius y = n) (hz : radius z = n) (x : Freq) :
    circleDistance x z ≤ circleDistance x y + circleDistance y z := by
  have hp := denominator_pos hn hy x
  have hq := denominator_pos hn hz y
  have hs := Nat.le_of_dvd (Nat.mul_pos hp hq) (denominator_triangle hn hy hz x)
  have hh := Real.log_le_log (by exact_mod_cast denominator_pos hn hz x :
    (0:ℝ) < denominator x z) (by exact_mod_cast hs :
      (denominator x z : ℝ) ≤ (denominator x y : ℝ) * denominator y z)
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  unfold circleDistance
  linarith

theorem log_nat_nonneg (p : ℕ) : 0 ≤ Real.log p := by
  rcases Nat.eq_zero_or_pos p with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem primeWeight_mono {a b : Finset ℕ} (h : a ⊆ b) : primeWeight a ≤ primeWeight b :=
  sum_le_sum_of_subset_of_nonneg h fun p _ _ => log_nat_nonneg p

theorem weight_union {ι : Type} (s : Finset ι) (f : ι → Finset ℕ) :
    primeWeight (s.biUnion f) ≤ ∑ i ∈ s, primeWeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [primeWeight]
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi]
    have hh : primeWeight (f i ∪ s.biUnion f) + primeWeight (f i ∩ s.biUnion f) =
        primeWeight (f i) + primeWeight (s.biUnion f) := sum_union_inter
    have hn : 0 ≤ primeWeight (f i ∩ s.biUnion f) := sum_nonneg fun p _ => log_nat_nonneg p
    linarith

/-- The reference entry b itself is included among the tail rows. -/
theorem pool_transfer {ι : Type} [Fintype ι] (hn : 0 < n) {o : Freq} (ho : radius o = n)
    (u : ι → Freq) (hu : ∀ i, radius (u i) = n) (b : ι) (S : ι → Finset ℕ) :
    primeWeight ((univ.biUnion fun i => primeSupport (u i) (u b)) \ univ.biUnion S) ≤
    ∑ i, primeWeight (primeSupport (u i) o \ S i) := by
  refine (primeWeight_mono ?_).trans (weight_union univ (fun i => primeSupport (u i) o \ S i))
  intro p hp
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have hs := support_triangle hn ho (hu b) (u i) hi
  have he : primeSupport o (u b) = primeSupport (u b) o := by
    unfold primeSupport
    rw [denominator_symm ho (hu b)]
  rw [he] at hs
  have hN (j : ι) : p ∉ S j := fun h => hout (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)
  rcases mem_union.mp hs with h|h
  · exact mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨h,hN _⟩⟩
  · exact mem_biUnion.mpr ⟨b,mem_univ _,mem_sdiff.mpr ⟨h,hN _⟩⟩

def rowPool {r : ℕ} (R : Regime r) (n : ℕ) (hn : 0 < n) (H : ℝ) (hH : 1 ≤ H)
    (S : ℕ → Fin r → Finset ℕ) (hp : ∀ s i p, p ∈ S s i → Nat.Prime p)
    (hw : ∀ s, ∑ i, primeWeight (S s i) ≤ R.A s * H) : Pool R where
  n := n
  hn := hn
  H := H
  hH := hH
  S s := univ.biUnion (S s)
  prime s p h := by obtain ⟨i,_,hi⟩ := mem_biUnion.mp h; exact hp s i p hi
  cost s := (weight_union univ _).trans (hw s)

theorem admissible_of_rows {r : ℕ} (R : Regime r) (hn : 0 < n)
    {o : Freq} (ho : radius o = n) (H : ℝ) (hH : 1 ≤ H)
    (S : ℕ → Fin r → Finset ℕ) (hp : ∀ s i p, p ∈ S s i → Nat.Prime p)
    (hw : ∀ s, ∑ i, primeWeight (S s i) ≤ R.A s * H)
    (x y : Freq) (z : Fin r → Freq)
    (hc : ∀ i, radius (joinTuple x y z i) = n)
    (hd : Nondegenerate (joinTuple x y z))
    (hl : ∃ i j, R.c * H ≤ circleDistance (joinTuple x y z i) (joinTuple x y z j))
    (hu : ∀ i, circleDistance (joinTuple x y z i) o ≤ R.C * H / 2)
    (ht : ∀ s, ∑ i, primeWeight (primeSupport (z i) o \ S s i) ≤ R.η s * H) :
    Admissible (rowPool R n hn H hH S hp hw) x y z := by
  refine ⟨hc, hd, hl, ?_, ?_⟩
  · intro i j
    have he : circleDistance o (joinTuple x y z j) = circleDistance (joinTuple x y z j) o := by
      unfold circleDistance
      rw [denominator_symm ho (hc j)]
    have hh := distance_triangle hn ho (hc j) (joinTuple x y z i)
    rw [he] at hh
    change _ ≤ R.C * H
    linarith [hu i,hu j]
  · intro s
    have hz (i : Fin r) : radius (z i) = n := by
      simpa only [joinTuple,Fin.cons_succ] using hc i.succ.succ
    exact (pool_transfer hn ho z hz ⟨0,by have := R.many;omega⟩ (S s)).trans (ht s)

end Bourgain
