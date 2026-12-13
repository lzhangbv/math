import Bourgain.PoolTransfer
import Bourgain.RowEntropy

/-! One Markov inequality for all cutoffs. The weighted information increment
of the active bits simultaneously controls the tail of every prime pool. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law
variable {Ω I B L : Type} [Fintype Ω] [Fintype I] [Fintype B] (P : Law Ω)

def reveal (t : Ω → L) (A : Ω → Finset B) (b : B) (x : Ω) := (t x, decide (b ∈ A x))

def gain (t : Ω → L) (A : Ω → Finset B) (b : B) (x : Ω) :=
  Real.log (P.labelMass t (t x)) - Real.log (P.labelMass (reveal t A b) (reveal t A b x))

omit [Fintype B] in
theorem gain_nonneg (t : Ω → L) (A : Ω → Finset B) (b : B) (x : Ω) : 0 ≤ P.gain t A b x := by
  apply sub_nonneg.mpr
  apply Real.log_le_log (P.label_pos _ _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => (P.pos y).le)
  intro y hy
  simp only [mem_filter] at hy
  exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst hy.2⟩

omit [Fintype B] in
theorem gain_avg (t : Ω → L) (A : Ω → Finset B) (b : B) :
    (∑ x, P.p x * P.gain t A b x) = P.labelEntropy (reveal t A b) - P.labelEntropy t := by
  unfold labelEntropy
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by unfold gain; ring

variable (t : I → Ω → L) (A : I → Ω → Finset B) (w : B → ℝ)

def surprise (x : Ω) := ∑ b, w b * ∑ i, P.gain (t i) (A i) b x

theorem surprise_nonneg (hw : ∀ b, 0 ≤ w b) (x : Ω) : 0 ≤ P.surprise t A w x :=
  sum_nonneg fun b _ => mul_nonneg (hw b) (sum_nonneg fun _ _ => P.gain_nonneg _ _ _ _)

def Greedy (penalty : ℝ) : Prop := ∀ b : B,
  (∑ i, (P.labelEntropy (reveal (t i) (A i) b) - P.labelEntropy (t i))) ≤
    penalty * ∑ i, ∑ x, P.p x * (if b ∈ A i x then (1 : ℝ) else 0)

omit [Fintype B] in
theorem weighted_bits (w : B → ℝ) (b : B) :
    w b * (∑ i, ∑ x, P.p x * (if b ∈ A i x then (1 : ℝ) else 0)) =
      ∑ i, ∑ x, P.p x * (if b ∈ A i x then w b else 0) := by
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  split <;> ring

theorem surprise_avg {penalty K : ℝ} (hpen : 0 ≤ penalty) (hw : ∀ b, 0 ≤ w b)
    (hG : P.Greedy t A penalty) (hK : ∀ i x, ∑ b ∈ A i x, w b ≤ K) :
    (∑ x, P.p x * P.surprise t A w x) ≤ penalty * (Fintype.card I * K) := by
  let F (b : B) := ∑ i, ∑ x, P.p x * (if b ∈ A i x then w b else 0)
  have hu : (∑ b, F b) ≤ Fintype.card I * K := by
    unfold F
    rw [sum_comm]
    have ht (i : I) (_ : i ∈ univ) :
        ∑ b, ∑ x, P.p x * (if b ∈ A i x then w b else 0) ≤ K := by
      rw [sum_comm]
      calc
        _ ≤ ∑ x, P.p x * K := by
          refine sum_le_sum fun x _ => ?_
          rw [← Finset.mul_sum, ← sum_filter,filter_mem_eq_inter,univ_inter]
          exact mul_le_mul_of_nonneg_left (hK i x) (P.pos _).le
        _ = _ := by rw [← Finset.sum_mul,P.total,one_mul]
    simpa using sum_le_sum ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hpen)
  unfold surprise
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm]
  have he : ∀ i, ∑ x, P.p x * (w b * P.gain (t i) (A i) b x) =
      w b * (P.labelEntropy (reveal (t i) (A i) b) - P.labelEntropy (t i)) := by
    intro i
    rw [← P.gain_avg, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hG b) (hw b)).trans_eq ?_
  rw [mul_left_comm, weighted_bits]

def good (U : ℝ) := univ.filter fun x => P.surprise t A w x ≤ 20*U

theorem good_mass {U : ℝ} (hU : 0 < U) (hw : ∀ b, 0 ≤ w b)
    (h : ∑ x, P.p x * P.surprise t A w x ≤ U) :
    19/20 ≤ ∑ x ∈ P.good t A w U, P.p x := by
  let E := P.good t A w U
  have hm : 20*U * (∑ x ∈ Eᶜ, P.p x) ≤ U := by
    rw [Finset.mul_sum]
    refine le_trans ?_ h
    calc
      _ ≤ ∑ x ∈ Eᶜ, P.p x * P.surprise t A w x := by
        refine sum_le_sum fun x hx => ?_
        have hs : 20*U < P.surprise t A w x := by
          simpa [E,good] using hx
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hs.le (P.pos x).le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        mul_nonneg (P.pos _).le (P.surprise_nonneg t A w hw x))
  have hs := sum_add_sum_compl E P.p
  rw [P.total] at hs
  change 19/20 ≤ ∑ x ∈ E, P.p x
  apply le_of_mul_le_mul_left _ hU
  linarith [congrArg (fun a => U*a) hs]

/-- Tests whose conditional occurrence probability is at least exp(-u). -/
def retained (l : Ω → L) (D : Ω → Finset B) (v : L) (u : ℝ) :=
  univ.filter fun b => ∃ x, l x = v ∧ b ∈ D x ∧ P.gain l D b x ≤ u

omit [Fintype B] in
theorem active_mass (l : Ω → L) (D : Ω → Finset B) (x : Ω) (b : B) (h : b ∈ D x) :
    P.labelMass (reveal l D b) (reveal l D b x) =
      ∑ y ∈ univ.filter (fun y => l y = l x), P.p y * (if b ∈ D y then (1:ℝ) else 0) := by
  unfold labelMass
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : l y = l x <;> by_cases hb : b ∈ D y <;> simp [reveal,h,he,hb]

theorem retained_cost (l : Ω → L) (D : Ω → Finset B)
    {K : ℝ} (hw : ∀ b, 0 ≤ w b) (hK : ∀ x, ∑ b ∈ D x, w b ≤ K) (x : Ω) (u : ℝ) :
    (∑ b ∈ P.retained l D (l x) u, w b) ≤ Real.exp u * K := by
  let S := univ.filter fun y => l y = l x
  let V := P.retained l D (l x) u
  have ht (b : B) (hb : b ∈ V) : P.labelMass l (l x) ≤
      Real.exp u * ∑ y ∈ S, P.p y * (if b ∈ D y then (1:ℝ) else 0) := by
    obtain ⟨y,hy,hb,hu⟩ := (mem_filter.mp hb).2
    have h := (Real.log_le_iff_le_exp (P.label_pos l y)).mp (sub_le_iff_le_add.mp hu)
    rw [Real.exp_add, Real.exp_log (P.label_pos _ _), P.active_mass l D y b hb,hy] at h
    exact h
  have h1 := sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (ht b hb) (hw b)
  rw [← Finset.mul_sum] at h1
  apply le_of_mul_le_mul_left _ (P.label_pos l x)
  apply h1.trans
  simp only [mul_assoc,Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_comm]
  have hi (y : Ω) : (∑ b ∈ V, (if b ∈ D y then (1:ℝ) else 0)*w b) ≤ K := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (show V.filter (fun b => b ∈ D y) ⊆ D y from
      fun _ h => (mem_filter.mp h).2) (fun b _ _ => hw b)).trans (hK y)
  calc
    _ ≤ Real.exp u * ∑ y ∈ S, P.p y * K := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      refine sum_le_sum fun y _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hi y) (P.pos y).le
    _ = _ := by
      rw [← Finset.sum_mul]
      change Real.exp u * (P.labelMass l (l x) * K) = _
      ring

theorem good_tail {U : ℝ} (hw : ∀ b, 0 ≤ w b) (x : Ω) (hx : x ∈ P.good t A w U)
    {u : ℝ} (hu : 0 < u) :
    (∑ i, ∑ b ∈ A i x \ P.retained (t i) (A i) (t i x) u, w b) ≤ 20*U/u := by
  rw [le_div_iff₀ hu]
  have hh := (mem_filter.mp hx).2
  apply le_trans _ hh
  unfold surprise
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset B))]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (A i x \ P.retained (t i) (A i) (t i x) u))
    (fun b _ _ => mul_nonneg (hw b) (P.gain_nonneg (t i) (A i) b x)))
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b)
  by_contra! h
  exact (mem_sdiff.mp hb).2 (mem_filter.mpr
    ⟨mem_univ b,x,rfl,(mem_sdiff.mp hb).1,h.le⟩)

omit [Fintype B] in
theorem primes_of_tests (p : B → ℕ) (b : Finset B) :
    primeWeight (b.image p) ≤ ∑ i ∈ b, Real.log (p i) := by
  have he : b.image p = b.biUnion (fun i => {p i}) := by ext; simp [eq_comm]
  rw [he]
  simpa only [primeWeight,sum_singleton] using weight_union b (fun i => {p i})

/-- One event of mass at least 19/20, with all positive thresholds valid on
the same event. No countable union of individual exceptional events is used. -/
theorem common_pools (p : B → ℕ) {penalty K U : ℝ} (hpen : 0 ≤ penalty)
    (hG : P.Greedy t A penalty) (hK : ∀ i x, ∑ b ∈ A i x, Real.log (p b) ≤ K)
    (hU : 0 < U) (hbudget : penalty * (Fintype.card I * K) ≤ U) :
    ∃ E : Finset Ω, (19:ℝ)/20 ≤ ∑ x ∈ E, P.p x ∧
    ∃ S : I → L → ℝ → Finset ℕ, ∀ u : ℝ, 0 < u →
      (∀ i x, primeWeight (S i (t i x) u) ≤ Real.exp u * K) ∧
      ∀ x ∈ E, (∑ i, primeWeight ((A i x).image p \ S i (t i x) u)) ≤ 20*U/u := by
  let w := fun b => Real.log (p b)
  have hw : ∀ b, 0 ≤ w b := fun b => log_nat_nonneg _
  let V := fun i l u => P.retained (t i) (A i) l u
  refine ⟨P.good t A w U,
    P.good_mass t A w hU hw ((P.surprise_avg t A w hpen hw hG hK).trans hbudget),
    fun i l u => (V i l u).image p, fun u hu => ⟨?_,?_⟩⟩
  · intro i x
    exact (primes_of_tests p _).trans (P.retained_cost w (t i) (A i) hw (hK i) x u)
  · intro x hx
    refine le_trans ?_ (P.good_tail t A w hw x hx hu)
    refine sum_le_sum fun i _ => ?_
    refine (primeWeight_mono ?_).trans (primes_of_tests p (A i x \ V i (t i x) u))
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h1
    exact mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,fun h => h2 (mem_image_of_mem _ h)⟩,rfl⟩

end Bourgain.Law
