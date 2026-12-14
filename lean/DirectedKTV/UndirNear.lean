import DirectedKTV.UndirBase

/-! Near-graph counting on a fixed pair of vertices by distributing
one unit equally among all repairs. The reverse pivot is retained. -/
noncomputable section
namespace Undir
open Q8.Repair Finset Classical
open Q8.Sharp (GoodRow choices)
variable {n : ℕ} {d : Margin n} {A B : Table n} {x y i : Fin n}

theorem back (hne : x ≠ y) (g : GoodRow A x y i) (h : Graph A) :
    GoodRow (shift A i x y) y x i ∧ shift (shift A i x y) i y x = A := by
  obtain ⟨_,ha,hb⟩ := g
  have hi : i ≠ x := by rintro rfl; simp [h.diag] at ha
  refine ⟨⟨hi,by simp [shift,hne.symm],by simp [shift]⟩,?_⟩
  funext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = x
    · simp [shift,hk,hne,ha]
    by_cases hl : k = y <;> simp [shift,hl,hk,hb]
  by_cases hk : k = i
  · subst k
    rw [h.sym j i]
    by_cases hjx : j = x
    · simp [shift,hjx,hne,ha,hi.symm]
    by_cases hjy : j = y
    · subst j; simp [shift,hj,hb]
    simp [shift,hj,hjx,hjy,h.sym j i]
  simp [shift,hj,hk]

theorem degree (h : col A y + 2 ≤ col A x) (g : GoodRow A x y i) (hd : A i i = false) :
    (choices (shift A i x y) y x).card ≤ (choices A x y).card := by
  have hiy := g.1
  have hix : i ≠ x := by
    rintro rfl
    have a := g.2.1
    simp [hd] at a
  have e : choices (shift A i x y) y x = choices (move A i x y) y x := by
    unfold choices
    apply filter_congr
    intro j _
    simp [GoodRow,shift,move,hix.symm,hiy.symm]
  rw [e]
  exact Q8.Sharp.degree h i

def near (d : Margin n) (x y : Fin n) := univ.filter (fun A => Raw d A x y)

theorem near_count (d : Margin n) (ho : d y ≤ d x) :
    (near d x y).card ≤ Fintype.card (State d) := by
  let E := univ.filter (Exact d)
  have card : E.card = Fintype.card (State d) := by
    exact (Fintype.card_subtype _).symm
  rw [← card]
  by_cases he : x = y
  · subst y
    apply card_le_card
    intro A ha
    have h := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,⟨h.toGraph,fun j => Nat.add_right_cancel (h.cols j)⟩⟩
  let S := (near d x y).sigma fun A => choices A x y
  let T := E.sigma fun B => choices B y x
  let f := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 x y).card
  let g := fun p : Σ _ : Table n, Fin n => (1:ℝ) / (choices p.1 y x).card
  let u := fun p : Σ _ : Table n, Fin n => Sigma.mk (β:=fun _ => Fin n) (shift p.1 p.2 x y) p.2
  have info (p) (h : p ∈ S) : u p ∈ T ∧ shift (u p).1 (u p).2 y x = p.1 ∧ f p ≤ g (u p) := by
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    have raw := (mem_filter.mp ha).2
    have row := (mem_filter.mp hi).2
    have ex := fixed raw he row
    obtain ⟨b,inv⟩ := back he row raw.toGraph
    have mem : p.2 ∈ choices (u p).1 y x := mem_filter.mpr ⟨mem_univ _,b⟩
    refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,ex⟩,mem⟩,inv,?_⟩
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
  have lhs : ∑ p ∈ S, f p = ((near d x y).card : ℝ) := by
    rw [sum_sigma]
    trans ∑ _ ∈ near d x y, (1:ℝ)
    · apply sum_congr rfl
      intro A h
      obtain ⟨i,g⟩ := available_row (directs (mem_filter.mp h).2 he ho)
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
end Undir
