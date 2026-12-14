import DirectedKTV.UndirSwitch

/-! Four orderings of the same pair of perfect matchings, one per choice
of the initial vertex. Adjacent realizations determine both matchings. -/
noncomputable section
namespace Undir
open Q8.Repair Q8.Kernel Q8.Proposal Finset
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : State d} {p q : Quad n}

def hits (A B : State d) := (quads n).filter (fun q => run A q = B)

private theorem loss (hne : A ≠ B) (hit : run A p = B)
    {i j : Fin n} (ha : A.val i j = true) (hb : B.val i j = false) :
    (i = p 0 ∧ j = p 2) ∨ (i = p 1 ∧ j = p 3) ∨
    (i = p 2 ∧ j = p 0) ∨ (i = p 3 ∧ j = p 1) := by
  obtain ⟨⟨_,hx,_,hy⟩,hf⟩ := (run_spec hne).mp hit
  rw [← hf] at hb
  have h : Across p i j := by
    by_contra hn
    simp [toggle,ha,hn] at hb
  rcases h with ⟨rfl|rfl,rfl|rfl⟩ | ⟨rfl|rfl,rfl|rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · simp [hx] at ha
  · simp [hy] at ha
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  · rw [A.property.sym,hx] at ha; contradiction
  · rw [A.property.sym,hy] at ha; contradiction
  · exact .inr (.inr (.inr ⟨rfl,rfl⟩))

private theorem old_pair (hne : A ≠ B) (hit : run A p = B) :
    A.val (p 0) (p 2) = true ∧ B.val (p 0) (p 2) = false := by
  obtain ⟨⟨ha,_⟩,e⟩ := (run_spec hne).mp hit
  exact ⟨ha,by rw [← e]; simp [toggle,Across,ha]⟩

private theorem second (hne : A ≠ B) (hp : run A p = B) (hq : run A q = B)
    (h : p 0 = q 0) : p 2 = q 2 := by
  obtain ⟨ha,hb⟩ := old_pair hne hp
  rcases loss hne hq ha hb with g|g|g|g
  · exact g.2
  all_goals have := q.injective (h.symm.trans g.1); contradiction

theorem hits_inj (hne : A ≠ B) (hp : run A p = B) (hq : run A q = B)
    (h : p 0 = q 0) : p = q := by
  have h2 := second hne hp hq h
  have h3 : p 3 = q 3 := second hne.symm (run_rev hne hp) (run_rev hne hq) h
  have h1 : p 1 = q 1 := by
    obtain ⟨⟨_,_,ha,_⟩,e⟩ := (run_spec hne).mp hp
    have hb : B.val (p 1) (p 3) = false := by rw [← e]; simp [toggle,Across,ha]
    rcases loss hne hq ha hb with g|g|g|g
    · have := q.injective (h3.symm.trans g.2); contradiction
    · exact g.1
    all_goals have := q.injective (h3.symm.trans g.2); contradiction
  ext i : 1; fin_cases i
  · exact h
  · exact h1
  · exact h2
  · exact h3

def twin (p : Quad n) := quad (p 1) (p 0) (p 3) (p 2)
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))

def transpose (p : Quad n) := quad (p 2) (p 3) (p 0) (p 1)
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))
  (p.injective.ne (by decide)) (p.injective.ne (by decide))

theorem hit_twin (hne : A ≠ B) (hit : run A p = B) : run A (twin p) = B := by
  obtain ⟨⟨a,b,c,e⟩,he⟩ := (run_spec hne).mp hit
  refine (run_spec hne).mpr ⟨⟨c,e,a,b⟩,?_⟩
  rw [← he]
  funext i j
  have h : Across (twin p) i j ↔ Across p i j := by
    change ((i = p 1 ∨ i = p 0) ∧ (j = p 3 ∨ j = p 2)) ∨
      ((j = p 1 ∨ j = p 0) ∧ (i = p 3 ∨ i = p 2)) ↔ _
    unfold Across; grind
  simp only [toggle,h]

theorem hit_transpose (hne : A ≠ B) (hit : run A p = B) : run A (transpose p) = B := by
  obtain ⟨⟨a,b,c,e⟩,he⟩ := (run_spec hne).mp hit
  refine (run_spec hne).mpr ⟨⟨(A.property.sym _ _).trans a,(A.property.sym _ _).trans e,
    (A.property.sym _ _).trans c,(A.property.sym _ _).trans b⟩,?_⟩
  rw [← he]
  funext i j
  have h : Across (transpose p) i j ↔ Across p i j := by
    change ((i = p 2 ∨ i = p 3) ∧ (j = p 0 ∨ j = p 1)) ∨
      ((j = p 2 ∨ j = p 3) ∧ (i = p 0 ∨ i = p 1)) ↔ _
    unfold Across; grind
  simp only [toggle,h]

theorem multiplicity (hs : Switch A B) : (hits A B).card = 4 := by
  have hne := hs.ne
  obtain ⟨p,h⟩ := hs
  have hp : run A p = B := (run_spec hne).mpr h
  let S : Finset (Fin n) := {p 0,p 1,p 2,p 3}
  have card : S.card = 4 := by simp [S,p.injective.eq_iff]
  rw [← card]
  apply card_bij (fun q _ => q 0)
  · intro q hq
    obtain ⟨a,b⟩ := old_pair hne (mem_filter.mp hq).2
    rcases loss hne hp a b with g|g|g|g <;> simp [S,g.1]
  · intro q hq r hr eq
    exact hits_inj hne (mem_filter.mp hq).2 (mem_filter.mp hr).2 eq
  · intro i hi
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩
    · exact ⟨twin p,mem_filter.mpr ⟨mem_univ _,hit_twin hne hp⟩,rfl⟩
    · exact ⟨transpose p,mem_filter.mpr ⟨mem_univ _,hit_transpose hne hp⟩,rfl⟩
    · exact ⟨twin (transpose p),mem_filter.mpr
        ⟨mem_univ _,hit_twin hne (hit_transpose hne hp)⟩,rfl⟩

theorem no_hit (hne : A ≠ B) (hs : ¬Switch A B) : (hits A B).card = 0 := by
  by_contra hn
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact hs ⟨p,(run_spec hne).mp (mem_filter.mp hp).2⟩
end Undir
