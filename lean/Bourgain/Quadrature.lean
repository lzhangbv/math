import Bourgain.Lift
import Mathlib.Algebra.BigOperators.Expect

/-! Exact finite quadrature for the lifted frequency group. For each required
nonzero frequency include an independent two-point average that kills it.
This replaces Pontryagin duality for any finite list of moment identities. -/
noncomputable section
open Finset
open scoped ComplexConjugate Classical BigOperators
namespace Bourgain

abbrev LiftFreq := Freq × ℂ

theorem complex_separates (z : ℂ) (hz : z ≠ 0) : ∃ f : ℂ →+ ℝ, f z ≠ 0 := by
  by_cases h : z.re = 0
  · exact ⟨Complex.imAddGroupHom, fun e => hz (Complex.ext h e)⟩
  · exact ⟨Complex.reAddGroupHom,h⟩

theorem projection_exists (z : LiftFreq) : ∃ f : LiftFreq →+ ℝ, z ≠ 0 → f z ≠ 0 := by
  by_cases h1 : z.1 = 0
  · by_cases h2 : z.2 = 0
    · exact ⟨0,fun h => (h (Prod.ext h1 h2)).elim⟩
    · obtain ⟨f,hf⟩ := complex_separates _ h2
      exact ⟨f.comp (AddMonoidHom.snd _ _), fun _ => hf⟩
  · obtain ⟨f,hf⟩ := complex_separates _ ((map_ne_zero_iff plane plane_injective).mpr h1)
    exact ⟨(f.comp plane).comp (AddMonoidHom.fst _ _), fun _ => hf⟩

def projection (z : LiftFreq) := Classical.choose (projection_exists z)
def bitPhase (z : LiftFreq) (b : Bool) (x : LiftFreq) : ℂ :=
  if b then Complex.exp (((Real.pi * (projection z x / projection z z) : ℝ) : ℂ) * Complex.I)
  else 1

theorem bitPhase_add (z : LiftFreq) (b : Bool) (x y : LiftFreq) :
    bitPhase z b (x+y) = bitPhase z b x * bitPhase z b y := by
  cases b
  · simp [bitPhase]
  · simp only [bitPhase, ↓reduceIte, map_add, add_div, mul_add, Complex.ofReal_add, add_mul,
      Complex.exp_add]

theorem bitPhase_neg (z : LiftFreq) (b : Bool) (x : LiftFreq) :
    bitPhase z b (-x) = conj (bitPhase z b x) := by
  cases b
  · simp [bitPhase]
  · simp [bitPhase,← Complex.exp_conj, neg_div]

theorem bitPhase_sum {z : LiftFreq} (hz : z ≠ 0) : ∑ b, bitPhase z b z = 0 := by
  have he : projection z z ≠ 0 := Classical.choose_spec (projection_exists z) hz
  simp [bitPhase,div_self he,Complex.exp_pi_mul_I]

variable {s : Finset LiftFreq}

abbrev Sample (s : Finset LiftFreq) := ↥s → Bool

def phase (ω : Sample s) (x : LiftFreq) : ℂ := ∏ z : ↥s, bitPhase z.val (ω z) x

theorem phase_zero (ω : Sample s) : phase ω 0 = 1 := by
  simp [phase,bitPhase]

theorem phase_add (ω : Sample s) (x y : LiftFreq) :
    phase ω (x+y) = phase ω x * phase ω y := by
  simp only [phase,bitPhase_add,prod_mul_distrib]

theorem phase_neg (ω : Sample s) (x : LiftFreq) : phase ω (-x) = conj (phase ω x) := by
  simp only [phase,bitPhase_neg,map_prod]

theorem phase_sum {ι : Type} (ω : Sample s) (f : ι → LiftFreq) (t : Finset ι) :
    phase ω (∑ i ∈ t, f i) = ∏ i ∈ t, phase ω (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [phase_zero]
  | @insert i t hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem quadrature {x : LiftFreq} (hx : x ∈ s) :
    (𝔼 ω : Sample s, phase ω x) = if x = 0 then 1 else 0 := by
  by_cases hz : x = 0
  · subst x
    simp [phase_zero]
  · rw [ite_eq_right hz, Fintype.expect_eq_sum_div_card]
    have he : (∑ ω : Sample s, phase ω x) = 0 := by
      unfold phase
      rw [← Fintype.prod_sum (fun (z : ↥s) (b : Bool) => bitPhase z.val b x)]
      exact prod_eq_zero (mem_univ (⟨x,hx⟩ : ↥s)) (bitPhase_sum hz)
    rw [he,zero_div]

def liftSeries {ι : Type} [Fintype ι] (v : ι → LiftFreq) (w : ι → ℝ)
    (ω : Sample s) := ∑ i, (w i : ℂ) * phase ω (v i)

variable {ι : Type} [Fintype ι]

theorem lift_parseval (v : ι → LiftFreq) (w : ι → ℝ) (hs : ∀ i j, v i - v j ∈ s) :
    (𝔼 ω : Sample s, ‖liftSeries v w ω‖ ^ 2) =
      ∑ i, ∑ j, if v i = v j then w i * w j else 0 := by
  have he (ω : Sample s) : ((‖liftSeries v w ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (w i : ℂ) * w j * phase ω (v i - v j) := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [liftSeries,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul,
      sub_eq_add_neg,phase_add,phase_neg]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  apply Complex.ofReal_injective
  have hc : ∀ f : Sample s → ℝ, ((𝔼 ω, f ω : ℝ) : ℂ) = 𝔼 ω, (f ω : ℂ) := by
    intro f
    simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
      Complex.ofReal_natCast]
  rw [hc]
  simp_rw [he,expect_sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_expect, quadrature (hs i j)]
  by_cases h : v i = v j <;> simp [h,sub_eq_zero]

def liftSum (k : ℕ) (v : ι → LiftFreq) (x : Fin k → ι) := ∑ i, v (x i)
def liftEnergy (k : ℕ) (v : ι → LiftFreq) (w : ι → ℝ) : ℝ :=
  ∑ x, ∑ y, if liftSum k v x = liftSum k v y
      then tupleProd k w x * tupleProd k w y else 0

def spectrum (k : ℕ) (v : ι → LiftFreq) : Finset LiftFreq :=
  univ.image (fun p : (Fin k → ι) × (Fin k → ι) => liftSum k v p.1 - liftSum k v p.2)

theorem lift_pow (v : ι → LiftFreq) (w : ι → ℝ) (k : ℕ) (ω : Sample s) :
    liftSeries v w ω ^ k = liftSeries (liftSum k v) (tupleProd k w) ω := by
  calc
    _ = ∏ _ : Fin k, ∑ i, (w i : ℂ) * phase ω (v i) := by simp [liftSeries]
    _ = _ := by
      rw [Fintype.prod_sum (fun (_ : Fin k) (i : ι) => (w i : ℂ) * phase ω (v i))]
      exact sum_congr rfl fun x _ => by
        simp only [tupleProd,liftSum,phase_sum,prod_mul_distrib,Complex.ofReal_prod]

theorem lift_even (k : ℕ) (v : ι → LiftFreq) (w : ι → ℝ) (hs : spectrum k v ⊆ s) :
    (𝔼 ω : Sample s, ‖liftSeries v w ω‖ ^ (2*k)) = liftEnergy k v w := by
  have hh (x y : Fin k → ι) : liftSum k v x - liftSum k v y ∈ s :=
    hs (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
  have h := lift_parseval _ (tupleProd k w) hh
  simp_rw [← lift_pow,norm_pow, ← pow_mul, Nat.mul_comm k 2] at h
  exact h

def slope (a : ℂ) (x : Freq) : LiftFreq := (x,a*plane x)

omit [Fintype ι] in
theorem slope_sum (k : ℕ) (a : ℂ) (v : ι → Freq) (x : Fin k → ι) :
    liftSum k (slope a ∘ v) x = slope a (tupleSum k v x) := by
  apply Prod.ext <;> simp only [liftSum,slope,Function.comp_apply,tupleSum, map_sum,
    Finset.mul_sum,Prod.fst_sum,Prod.snd_sum]

theorem slope_even (k : ℕ) (a : ℂ) (v : ι → Freq) (w : ι → ℝ)
    (hs : spectrum k (slope a ∘ v) ⊆ s) :
    (𝔼 ω : Sample s, ‖liftSeries (slope a ∘ v) w ω‖ ^ (2*k)) = energy k v w := by
  rw [lift_even k _ _ hs]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hinj : Function.Injective (slope a) := fun _ _ h => congrArg Prod.fst h
  simp only [slope_sum,hinj.eq_iff]

variable {κ : Type} [Fintype κ]

theorem liftSeries_product (v : ι → LiftFreq) (u : κ → LiftFreq)
    (f : ι → ℝ) (g : κ → ℝ) (ω : Sample s) :
    liftSeries v f ω * liftSeries u g ω =
      liftSeries (fun p : ι × κ => v p.1 + u p.2) (fun p => f p.1 * g p.2) ω := by
  unfold liftSeries
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [phase_add,Complex.ofReal_mul]
  ring

theorem slopes_even {a b : ℂ} (hab : a ≠ b) (k : ℕ) (v : ι → Freq) (u : κ → Freq)
    (f : ι → ℝ) (g : κ → ℝ)
    (hs : ∀ x y z w, liftPair a b (tupleSum k v x) (tupleSum k u y) -
         liftPair a b (tupleSum k v z) (tupleSum k u w) ∈ s) :
    (𝔼 ω : Sample s, ‖liftSeries (slope a ∘ v) f ω *
      liftSeries (slope b ∘ u) g ω‖ ^ (2*k)) = energy k v f * energy k u g := by
  let F := fun p : (Fin k → ι) × (Fin k → κ) =>
    liftPair a b (tupleSum k v p.1) (tupleSum k u p.2)
  let W := fun p : (Fin k → ι) × (Fin k → κ) => tupleProd k f p.1 * tupleProd k g p.2
  have h (ω : Sample s) :
      (liftSeries (slope a ∘ v) f ω * liftSeries (slope b ∘ u) g ω) ^ k =
        liftSeries F W ω := by
    rw [mul_pow,lift_pow,lift_pow,liftSeries_product]
    simp only [slope_sum]
    rfl
  have he := lift_parseval F W (s := s) (fun p q => hs p.1 p.2 q.1 q.2)
  simp_rw [← h,norm_pow,← pow_mul,Nat.mul_comm k 2] at he
  rw [he,← liftedMoment_eq hab]
  simp only [Fintype.sum_prod_type, liftedMoment, F,W]

/-- Dropping the second equation is valid for nonnegative weights. -/
theorem lift_even_majorant (k : ℕ) (v : ι → LiftFreq) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : spectrum k v ⊆ s) :
    (𝔼 ω : Sample s, ‖liftSeries v w ω‖ ^ (2*k)) ≤ energy k (Prod.fst ∘ v) w := by
  rw [lift_even k _ _ hs]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  have hn (u : Fin k → ι) : 0 ≤ tupleProd k w u := prod_nonneg fun i _ => hw _
  by_cases h : liftSum k v x = liftSum k v y
  · have he : tupleSum k (Prod.fst ∘ v) x = tupleSum k (Prod.fst ∘ v) y := by
      simpa only [liftSum,tupleSum,Prod.fst_sum,Function.comp_apply] using congrArg Prod.fst h
    simp [h, he]
  · rw [ite_eq_right h]
    split
    · exact mul_nonneg (hn _) (hn _)
    · exact le_rfl

end Bourgain
