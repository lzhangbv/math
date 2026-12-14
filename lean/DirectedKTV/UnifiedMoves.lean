import DirectedKTV.UnifiedTickets

/-! # Feasibility checks, exact margin preservation, and reversal -/
noncomputable section
namespace Q8.Unified
open Q8.Repair Q8.Kernel Finset
open scoped Classical
variable {n k : ℕ} {r c : Margin n}

private theorem edge_row {s t : Finset (Fin n)} (f : ↥s ≃ ↥t) (i : Fin n) :
    (∑ j, if edge f i j then 1 else 0 : ℕ) = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · have eq (j) : edge f i j ↔ j = (f ⟨i,hi⟩).val :=
      ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨hi,h.symm⟩⟩
    simp [eq,hi]
  · simp [edge,hi]

private theorem edge_col {s t : Finset (Fin n)} (f : ↥s ≃ ↥t) (j : Fin n) :
    (∑ i, if edge f i j then 1 else 0 : ℕ) = if j ∈ t then 1 else 0 := by
  have eq (i) : edge f i j ↔ edge f.symm j i := by
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨(f ⟨i,h⟩).property,congrArg Subtype.val (f.symm_apply_apply ⟨i,h⟩)⟩
    · rintro ⟨h,rfl⟩
      exact ⟨(f.symm ⟨j,h⟩).property,congrArg Subtype.val (f.apply_symm_apply ⟨j,h⟩)⟩
  simp_rw [eq]
  exact edge_row _ _

/-- In the three-by-three case a remaining position must be a forbidden
diagonal position. Both proposed matchings are required to avoid it. -/
def Common (p : Ticket n k) := k = 3 → ∃ i, i ∈ p.fst.1.val ∧ i ∈ p.fst.2.val

structure Ready (p : Ticket n k) (A : State r c) : Prop where
  common : Common p
  occupied : ∀ i j, old p i j → i ≠ j ∧ A.val i j = true
  free : ∀ i j, new p i j → i ≠ j ∧ A.val i j = false

variable {p q : Ticket n k} {A B : State r c}

theorem remaining (h : Ready p A) (hk : k = 3) :
    ∃ i, i ∈ p.fst.1.val ∧ i ∈ p.fst.2.val ∧ ¬ old p i i ∧ ¬ new p i i := by
  obtain ⟨i,hi,hj⟩ := h.common hk
  exact ⟨i,hi,hj,fun e => (h.occupied i i e).1 rfl,fun e => (h.free i i e).1 rfl⟩

def update (p : Ticket n k) (A : State r c) : Table n :=
  fun i j => if old p i j then false else if new p i j then true else A.val i j

private theorem change (h : Ready p A) (i j : Fin n) :
    (update p A i j).toNat + (if old p i j then 1 else 0) =
      (A.val i j).toNat + (if new p i j then 1 else 0) := by
  by_cases ho : old p i j
  · simp [update,ho,disjoint p i j ho,(h.occupied i j ho).2]
  by_cases hn : new p i j
  · simp [update,ho,hn,(h.free i j hn).2]
  simp [update,ho,hn]

theorem exact_update (h : Ready p A) : Exact r c (update p A) := by
  constructor
  · intro i
    have hn : ¬new p i i := fun e => (h.free i i e).1 rfl
    simp [update,hn,A.property.diag]
  · intro i
    have he := sum_congr (s₁ := univ) rfl (fun j _ => change h i j)
    simp only [sum_add_distrib] at he
    rw [edge_row p.snd.val.1 i, edge_row p.snd.val.2 i] at he
    exact (Nat.add_right_cancel he).trans (A.property.rows i)
  · intro j
    have he := sum_congr (s₁ := univ) rfl (fun i _ => change h i j)
    simp only [sum_add_distrib] at he
    rw [edge_col p.snd.val.1 j, edge_col p.snd.val.2 j] at he
    exact (Nat.add_right_cancel he).trans (A.property.cols j)

def run (p : Ticket n k) (A : State r c) : State r c :=
  if h : Ready p A then ⟨update p A,exact_update h⟩ else A

structure Goes (p : Ticket n k) (A B : State r c) : Prop where
  common : Common p
  del : ∀ i j, old p i j ↔ A.val i j = true ∧ B.val i j = false
  add : ∀ i j, new p i j ↔ A.val i j = false ∧ B.val i j = true

theorem Goes.rev (h : Goes p A B) : Goes (Unified.rev p) B A :=
  ⟨h.common,fun i j => (h.add i j).trans and_comm,
    fun i j => (h.del i j).trans and_comm⟩

theorem Goes.ready (h : Goes p A B) : Ready p A := by
  refine ⟨h.common,?_,?_⟩
  · intro i j h₀
    have hv := ((h.del i j).mp h₀).1
    exact ⟨by rintro rfl; simp [A.property.diag] at hv,hv⟩
  · intro i j h₀
    have hv := (h.add i j).mp h₀
    exact ⟨by rintro rfl; simp [B.property.diag] at hv,hv.1⟩

theorem Goes.run_eq (h : Goes p A B) : run p A = B := by
  rw [run,dite_eq_left h.ready]
  apply Subtype.ext
  change update p A = B.val
  funext i j
  unfold update
  simp only [h.del,h.add]
  cases A.val i j <;> cases B.val i j <;> decide

theorem run_spec (hne : A ≠ B) : run p A = B ↔ Goes p A B := by
  refine ⟨?_,Goes.run_eq⟩
  intro hr
  by_cases h : Ready p A
  · rw [run,dite_eq_left h] at hr
    have hb : update p A = B.val := congrArg Subtype.val hr
    have he (i j : Fin n) :
        (old p i j ↔ A.val i j = true ∧ B.val i j = false) ∧
        (new p i j ↔ A.val i j = false ∧ B.val i j = true) := by
      rw [← hb]
      by_cases ho : old p i j
      · simp [update,ho,disjoint p i j ho,(h.occupied i j ho).2]
      by_cases hn : new p i j
      · simp [update,ho,hn,(h.free i j hn).2]
      cases e : A.val i j <;> simp [update,ho,hn,e]
    exact ⟨h.common,fun i j => (he i j).1,fun i j => (he i j).2⟩
  · rw [run,dite_eq_right h] at hr
    exact (hne hr).elim

theorem unique_ticket (hp : Goes p A B) (hq : Goes q A B) : p = q :=
  ticket_ext (fun i j => (hp.del i j).trans (hq.del i j).symm)
    (fun i j => (hp.add i j).trans (hq.add i j).symm)

theorem reverse_run (h : run p A ≠ A) : run (rev p) A = A := by
  have hr := (run_spec (Ne.symm h)).mp (show run p A = run p A from rfl)
  by_contra h'
  have hs := (run_spec (Ne.symm h')).mp (show run (rev p) A = run (rev p) A from rfl)
  obtain ⟨i,j,ho,hn⟩ : ∃ i j, A.val i j ≠ (run p A).val i j ∧
      (old p i j ∨ new p i j) := by
    by_contra hh
    apply h
    apply Subtype.ext
    funext i j
    by_contra he
    apply hh
    refine ⟨i,j,Ne.symm he,?_⟩
    rw [hr.del,hr.add]
    revert he
    cases A.val i j <;> cases (run p A).val i j <;> decide
  rcases hn with hn|hn
  · have h₁ := (hr.ready.occupied _ _ hn).2
    have h₂ := (hs.ready.free i j hn).2
    simp [h₁] at h₂
  · have h₁ := (hr.ready.free _ _ hn).2
    have h₂ := (hs.ready.occupied i j hn).2
    simp [h₁] at h₂
end Q8.Unified
