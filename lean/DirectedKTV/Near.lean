import DirectedKTV.Incidence
import Mathlib.Tactic.FieldSimp

/-! Count near tables by their repair multiplicities. -/
noncomputable section
namespace Q8.Sharp
open Repair Kernel Finset Classical
variable {n : ℕ} {r c : Margin n} {A B : Table n} {x y i : Fin n}

def GoodRow (A : Table n) (x y i : Fin n) :=
  i ≠ y ∧ A i x = true ∧ A i y = false

def choices (A : Table n) (x y : Fin n) :=
  univ.filter (GoodRow A x y)

theorem moves (h : Raw r c A x y) (hne : x ≠ y) (g : GoodRow A x y i) :
    Exact r c (move A i x y) ∧ ham (move A i x y) A = 2 := by
  obtain ⟨ht,hx,hy⟩ := g
  refine ⟨ ⟨?_, ?_, ?_⟩, move_ham hne hx hy⟩
  · intro j
    by_cases hi : j = i
    · subst j
      simp [move, ht, h.diag]
    · simp [move, hi, h.diag]
  · intro l
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun j _ => move_cell hne hx hy l j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, sum_hit] at he
    exact (Nat.add_right_cancel he).trans (h.rows l)
  · intro j
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun l _ => move_cell hne hx hy l j)
    simp only [Finset.sum_add_distrib, sum_at] at he
    exact Nat.add_right_cancel (he.trans (h.cols j))

theorem rawDiff (h : Raw r c A x y) (hne : x ≠ y) (ho : c y ≤ c x) :
    col A y + 2 ≤ col A x := by
  have hx := h.cols x
  have hy := h.cols y
  simp [hit,hne,Ne.symm hne] at hx hy
  omega

theorem localRepair (h : Raw r c A x y) (ho : c y ≤ c x) :
    ∃ (i : Fin n) (B : Table n), Exact r c B ∧ ham B A ≤ 2 ∧ (x = y → B = A) ∧
      ∀ s t, A s t ≠ B s t → s = i ∧ (t = x ∨ t = y) := by
  by_cases he : x = y
  · subst y
    exact ⟨x,A,⟨h.diag,h.rows,fun j => Nat.add_right_cancel (h.cols j)⟩,
      by simp,fun _ => rfl,fun _ _ ne => (ne rfl).elim⟩
  obtain ⟨i,g⟩ := available_row (rawDiff h he ho)
  obtain ⟨ex,dist⟩ := moves h he (i:=i) g
  refine ⟨i,_,ex,dist.le,fun e => (he e).elim,?_⟩
  intro s t ne
  by_cases hs : s = i
  · refine ⟨hs,?_⟩
    by_contra! ht
    exact ne (by simp [move,hs,ht])
  exact (ne (by simp [move,hs])).elim

theorem back (hne : x ≠ y) (g : GoodRow A x y i) (hd : A i i = false) :
    GoodRow (move A i x y) y x i ∧ move (move A i x y) i y x = A := by
  obtain ⟨_,ha,hb⟩ := g
  have hi : i ≠ x := by rintro rfl; simp [hd] at ha
  refine ⟨⟨hi,by simp [move,hne.symm],by simp [move]⟩,?_⟩
  funext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = x
    · simp [move,hk,hne,ha]
    by_cases hl : k = y <;> simp [move,hl,hk,hb]
  simp [move,hj]

theorem degree (h : col A y + 2 ≤ col A x) (t : Fin n) :
    (choices (move A t x y) y x).card ≤ (choices A x y).card := by
  have le (i : Fin n) :
      (if GoodRow (move A t x y) y x i then 1 else 0) + (A i x).toNat ≤
      (if GoodRow A x y i then 1 else 0) + (A i y).toNat + hit y i + hit t i := by
    unfold GoodRow hit move
    cases A i x <;> cases A i y <;> simp <;> grind
  have he := sum_le_sum (s:=univ) (fun i _ => le i)
  simp only [sum_add_distrib,sum_boole,sum_hit] at he
  have hh : (choices (move A t x y) y x).card + col A x ≤ (choices A x y).card + col A y + 1 + 1 := he
  omega

def near (r c : Margin n) (x y : Fin n) := univ.filter (fun A => Raw r c A x y)

theorem near_count (r c : Margin n) (ho : c y ≤ c x) :
    (near r c x y).card ≤ Fintype.card (State r c) := by
  let E := univ.filter (Exact r c)
  have card : E.card = Fintype.card (State r c) := by
    exact (Fintype.card_subtype _).symm
  rw [← card]
  by_cases he : x = y
  · subst y
    apply card_le_card
    intro A ha
    have h := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,⟨h.diag,h.rows,fun j => Nat.add_right_cancel (h.cols j)⟩⟩
  let S := (near r c x y).sigma fun A => choices A x y
  let T := E.sigma fun B => choices B y x
  let f := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 x y).card
  let g := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 y x).card
  let u := fun p : Σ _ : Table n, Fin n => Sigma.mk (β:=fun _ => Fin n) (move p.1 p.2 x y) p.2
  have info (p) (h : p ∈ S) : u p ∈ T ∧ move (u p).1 (u p).2 y x = p.1 ∧ f p ≤ g (u p) := by
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    have raw := (mem_filter.mp ha).2
    have row := (mem_filter.mp hi).2
    have ex := (moves raw he row).1
    obtain ⟨b,inv⟩ := back he row (raw.diag p.2)
    have mem : p.2 ∈ choices (u p).1 y x := mem_filter.mpr ⟨mem_univ _,b⟩
    refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,ex⟩,mem⟩,inv,?_⟩
    exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr ⟨_,mem⟩)
      (by exact_mod_cast degree (rawDiff raw he ho) p.2)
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
  have lhs : ∑ p ∈ S, f p = ((near r c x y).card : ℝ) := by
    rw [sum_sigma]
    trans ∑ _ ∈ near r c x y, (1:ℝ)
    · apply sum_congr rfl
      intro A h
      obtain ⟨i,g⟩ := available_row (rawDiff (mem_filter.mp h).2 he ho)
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
end Q8.Sharp
