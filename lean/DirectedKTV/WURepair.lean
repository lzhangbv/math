import DirectedKTV.UndirNear
import Mathlib.Combinatorics.Hall.Finite

/-! A Hall certificate for an injective undirected repair. Each row
transfer in the certificate moves one edge to a common neighbour. -/
noncomputable section
namespace Undir.Rev
open Q8.Repair Finset
open Q8.Sharp (GoodRow choices)
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : Table n} {x y i : Fin n}

theorem region (he : x ≠ y) (ho : d y ≤ d x)
    (M E : Finset (Table n)) (hm : ∀ A ∈ M, Raw d A x y)
    (hE : ∀ A ∈ M, ∀ i, GoodRow A x y i → shift A i x y ∈ E) : M.card ≤ E.card := by
  let S := M.sigma fun A => choices A x y
  let T := E.sigma fun B => choices B y x
  let f := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 x y).card
  let g := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 y x).card
  let u := fun p : Σ _ : Table n, Fin n => Sigma.mk (β:=fun _ => Fin n) (shift p.1 p.2 x y) p.2
  have info (p) (h : p ∈ S) : u p ∈ T ∧ shift (u p).1 (u p).2 y x = p.1 ∧ f p ≤ g (u p) := by
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    have raw := hm _ ha
    have row := (mem_filter.mp hi).2
    obtain ⟨b,inv⟩ := back he row raw.toGraph
    have mem : p.2 ∈ choices (u p).1 y x := mem_filter.mpr ⟨mem_univ _,b⟩
    refine ⟨mem_sigma.mpr ⟨hE _ ha _ row,mem⟩,inv,?_⟩
    exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr ⟨_,mem⟩)
      (by exact_mod_cast degree (directs raw he ho) row (raw.diag p.2))
  have agg : ∑ p ∈ S, f p ≤ ∑ p ∈ T, g p := by
    apply sum_le_sum_of_injOn u
    · intro p hp q hq eq
      have hb : p.1 = q.1 := by rw [← (info p hp).2.1,eq,(info q hq).2.1]
      have hi : p.2 = q.2 := by exact (show (u p).2 = (u q).2 from congrArg (fun a : Σ _ : Table n, Fin n => a.2) eq)
      exact Sigma.ext hb (heq_of_eq hi)
    · exact image_subset_iff.mpr (fun p hp => (info p hp).1)
    · exact fun p hp => (info p hp).2.2
    · intro a _ _
      unfold g
      positivity
  have lhs : ∑ p ∈ S, f p = (M.card : ℝ) := by
    rw [sum_sigma]
    trans ∑ _ ∈ M, (1:ℝ)
    · apply sum_congr rfl
      intro A h
      obtain ⟨i,g⟩ := available_row (directs (hm _ h) he ho)
      have p : 0 < ((choices A x y).card : ℝ) := by
        exact_mod_cast card_pos.mpr (show (choices A x y).Nonempty from
          ⟨i,mem_filter.mpr ⟨mem_univ _,g⟩⟩)
      simp only [f,sum_const,nsmul_eq_mul]
      field_simp
    · simp
  have rhs : ∑ p ∈ T, g p ≤ (E.card:ℝ) := by
    rw [sum_sigma]
    trans ∑ _ ∈ E, (1:ℝ)
    · apply sum_le_sum
      intro B _
      simp only [g,sum_const,nsmul_eq_mul]
      by_cases h : (choices B y x).card = 0
      · simp [h]
      · have : 0 < ((choices B y x).card:ℝ) := by positivity
        field_simp; exact le_rfl
    · simp
  exact_mod_cast lhs.symm.le.trans (agg.trans rhs)

def Output (A : Table n) (x y : Fin n) (B : Table n) :=
  if x = y then B = A else ∃ i, GoodRow A x y i ∧ B = shift A i x y

theorem injections (d : Margin n) (x y : Fin n) (ho : d y ≤ d x) :
    ∃ f : {A // Raw d A x y} → Table n,
      Function.Injective f ∧ ∀ a, Output a.val x y (f a) := by
  by_cases he : x = y
  · exact ⟨Subtype.val, Subtype.val_injective, fun a => by simp [Output,he]⟩
  let t := fun a : {A // Raw d A x y} => univ.filter (Output a.val x y)
  refine ((Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp ?_).imp ?_
  rotate_left
  · intro f H
    exact ⟨H.1,fun a => (mem_filter.mp (H.2 a)).2⟩
  intro s
  have hc := card_image_of_injective s (Subtype.val_injective (p:=fun A => Raw d A x y))
  rw [←hc]
  apply region he ho
  · rintro _ h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.property
  · intro _ h i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _, by
      rw [Output,ite_eq_right he]
      exact ⟨i,hi,rfl⟩⟩⟩

def map (d : Margin n) (x y : Fin n) (A : Table n) :=
  if h : d y ≤ d x ∧ Raw d A x y then (injections d x y h.1).choose ⟨A,h.2⟩ else A

theorem inj (ha : Raw d A x y) (hb : Raw d B x y) (ho : d y ≤ d x)
    (eq : map d x y A = map d x y B) : A = B := by
  rw [map,dite_eq_left ⟨ho,ha⟩,map,dite_eq_left ⟨ho,hb⟩] at eq
  exact congrArg Subtype.val ((injections d x y ho).choose_spec.1 eq)

theorem output (ha : Raw d A x y) (ho : d y ≤ d x) : Output A x y (map d x y A) := by
  rw [map,dite_eq_left ⟨ho,ha⟩]
  exact (injections d x y ho).choose_spec.2 _

theorem repaired (ha : Raw d A x y) (ho : d y ≤ d x) : Exact d (map d x y A) := by
  have h := output ha ho
  unfold Output at h
  split at h
  · subst y; rw [h]
    exact ⟨ha.toGraph,fun _ => Nat.add_right_cancel (ha.cols _)⟩
  · rename_i ne
    obtain ⟨i,hi,h⟩ := h
    rw [h]
    exact fixed ha ne hi

@[simp] theorem map_self (d : Margin n) (x : Fin n) (A : Table n) : map d x x A = A := by
  by_cases ha : Raw d A x x
  · simpa [Output] using output ha le_rfl
  simp [map,ha]
end Undir.Rev
