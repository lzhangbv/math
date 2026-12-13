import Bourgain.Fourth
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Int.Interval

/-! The full lattice circle, the symmetric maximum and the reduction from all
finite coefficient vectors to unit even nonnegative extremizers. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain

def Circle (n : ℕ) := {x : Freq // radius x = n}

theorem radius_bounds {n : ℕ} {x : Freq} (h : radius x = n) (i : Fin 2) :
    -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  have hq : x i ^ 2 ≤ (n : ℤ) := by
    unfold radius at h
    fin_cases i
    · change x 0 ^ 2 ≤ _
      linarith [sq_nonneg (x 1)]
    · change x 1 ^ 2 ≤ _
      linarith [sq_nonneg (x 0)]
  have hn : (0 : ℤ) ≤ n := by positivity
  constructor
  · by_contra! ht
    have h' : x i ≤ -(n : ℤ)-1 := by omega
    nlinarith [sq_nonneg (x i + 1)]
  · by_contra! ht
    have h' : (n : ℤ)+1 ≤ x i := by omega
    nlinarith [sq_nonneg (x i - 1)]

instance (n : ℕ) : Fintype (Circle n) := by
  have hf : {x : Freq | radius x = n}.Finite :=
    (Fintype.piFinset (fun _ : Fin 2 => Icc (-(n : ℤ)) (n : ℤ))).finite_toSet.subset
      (fun _ h => Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (radius_bounds h i))
  exact hf.fintype

variable {n : ℕ}
def point (x : Circle n) : Freq := x.val
def flip (n : ℕ) : Circle n ≃ Circle n where
  toFun x := ⟨-x.val, by simpa [radius] using x.property⟩
  invFun x := ⟨-x.val, by simpa [radius] using x.property⟩
  left_inv x := Subtype.ext (neg_neg _)
  right_inv x := Subtype.ext (neg_neg _)

theorem flip_flip (x : Circle n) : flip n (flip n x) = x := (flip n).left_inv x
theorem point_circle (hn : 1 ≤ n) : OnCircle n (@point n) :=
  ⟨hn, fun _ _ h => Subtype.ext h, fun x => x.property⟩

def evenUnit (n : ℕ) : Set (Circle n → ℝ) :=
  {a | (∀ x, 0 ≤ a x) ∧ (∀ x, a (flip n x) = a x) ∧ ∑ x, a x ^ 2 = 1}

theorem compact_evenUnit (n : ℕ) : IsCompact (evenUnit n) := by
  apply (isCompact_Icc (a := (0 : Circle n → ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset
  · have hc : IsClosed {a : Circle n → ℝ | ∀ x, 0 ≤ a x} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have he : IsClosed {a : Circle n → ℝ | ∀ x, a (flip n x) = a x} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (continuous_apply _) (continuous_apply x)
    exact hc.inter (he.inter (isClosed_eq (by fun_prop) continuous_const))
  · intro a ha
    refine ⟨ha.1, fun x => ?_⟩
    have h : a x ^ 2 ≤ ∑ i, a i ^ 2 := single_le_sum (fun i _ => sq_nonneg _) (mem_univ x)
    rw [ha.2.2] at h
    change a x ≤ 1
    nlinarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem energy_continuous (k : ℕ) (v : ι → Freq) : Continuous (energy k v) := by
  unfold energy collisions
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  by_cases h : tupleSum k v x = tupleSum k v y
  · simp only [h, ↓reduceIte, tupleProd]; fun_prop
  · simp only [h, ↓reduceIte]; exact continuous_const

def Extremal (k : ℕ) (a : Circle n → ℝ) : Prop :=
  a ∈ evenUnit n ∧ IsMaxOn (energy k point) (evenUnit n) a

theorem exists_extremal (k : ℕ) {a : Circle n → ℝ} (ha : a ∈ evenUnit n) :
    ∃ b : Circle n → ℝ, Extremal k b ∧ energy k point a ≤ energy k point b := by
  obtain ⟨b,hb,hm⟩ := (compact_evenUnit n).exists_isMaxOn ⟨a,ha⟩
    (energy_continuous k point).continuousOn
  exact ⟨b, ⟨hb,hm⟩,hm ha⟩

theorem energy_scale (k : ℕ) (v : ι → Freq) (b : ι → ℝ) (c : ℝ) :
    energy k v (fun i => c * b i) = c ^ (2*k) * energy k v b := by
  have h (x : Fin k → ι) : tupleProd k (fun i => c * b i) x = c ^ k * tupleProd k b x := by
    simp [tupleProd, prod_mul_distrib]
  unfold energy collisions
  simp_rw [h, Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split
  · rw [two_mul, pow_add]; ring
  · ring

theorem sum_embedding (e : ι → κ) (hi : Function.Injective e) (f : ι → ℝ) (g : κ → ℝ)
    (hg : ∀ j, 0 ≤ g j) (h : ∀ i, f i ≤ g (e i)) : ∑ i, f i ≤ ∑ j, g j := by
  calc
    _ ≤ ∑ i, g (e i) := sum_le_sum fun i _ => h i
    _ = ∑ j ∈ univ.image e, g j := (sum_image hi.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hg i)

theorem energy_embed (k : ℕ) {v : ι → Freq} {u : κ → Freq} (e : ι → κ)
    (he : Function.Injective e) (hu : ∀ i, u (e i) = v i)
    {b : ι → ℝ} {a : κ → ℝ} (hb : ∀ i, 0 ≤ b i) (ha : ∀ j, 0 ≤ a j)
    (h : ∀ i, b i ≤ a (e i)) : energy k v b ≤ energy k u a := by
  let E (x : Fin k → ι) : Fin k → κ := fun j => e (x j)
  have hinj : Function.Injective E := fun _ _ h => funext fun i => he (congrFun h i)
  have hn (x : Fin k → κ) : 0 ≤ tupleProd k a x := prod_nonneg fun i _ => ha _
  have ht (x : Fin k → ι) : tupleProd k b x ≤ tupleProd k a (E x) :=
    prod_le_prod₀ (fun i _ => hb _) (fun i _ => h _)
  have hs (x : Fin k → ι) : tupleSum k u (E x) = tupleSum k v x :=
    sum_congr rfl fun i _ => hu _
  unfold energy collisions
  apply sum_embedding E hinj
  · intro x
    exact sum_nonneg fun y _ => by split; exact mul_nonneg (hn _) (hn _); exact le_rfl
  intro x
  apply sum_embedding E hinj
  · intro y
    split
    · exact mul_nonneg (hn _) (hn _)
    · exact le_rfl
  intro y
  rw [hs, hs]
  split
  · exact mul_le_mul (ht x) (ht y) (prod_nonneg fun _ _ => hb _) (hn _)
  · exact le_rfl

end Bourgain
