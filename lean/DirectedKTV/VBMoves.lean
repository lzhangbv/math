import DirectedKTV.VBHost

/-! Ordered pairs of states for the two action relations of Section 2.
The three missing edges of the six-cycle are required to be absent from
the host, not just absent in the current state. -/
noncomputable section
namespace Q8.Matching
open Repair Kernel Moves
open scoped Classical
variable {a b : ℕ} {M : Matching a b} {r : Margin a} {c : Margin b}

def A4 (X Y : M.Fiber r c) : Prop :=
  ∃ i j p q, X.val i p = true ∧ X.val i q = false ∧ X.val j q = true ∧ X.val j p = false ∧
    Y.val i p = false ∧ Y.val i q = true ∧ Y.val j q = false ∧ Y.val j p = true ∧
    ∀ x y, ¬ ((x = i ∨ x = j) ∧ (y = p ∨ y = q)) → X.val x y = Y.val x y

def A6 (X Y : M.Fiber r c) : Prop :=
  ∃ i j k p q l, M.edge i p ∧ M.edge j q ∧ M.edge k l ∧
    X.val i q = true ∧ X.val j l = true ∧ X.val k p = true ∧
    X.val i l = false ∧ X.val k q = false ∧ X.val j p = false ∧
    Y.val i q = false ∧ Y.val j l = false ∧ Y.val k p = false ∧
    Y.val i l = true ∧ Y.val k q = true ∧ Y.val j p = true ∧
    ∀ x y, ¬ ((x = i ∨ x = j ∨ x = k) ∧ (y = p ∨ y = q ∨ y = l) ∧ ¬ M.edge x y) →
      X.val x y = Y.val x y

theorem A6.distinct_vertices {X Y : M.Fiber r c} (h : A6 X Y) :
    ∃ i j k p q l, M.edge i p ∧ M.edge j q ∧ M.edge k l ∧
      i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ p ≠ q ∧ q ≠ l ∧ l ≠ p := by
  obtain ⟨i,j,k,p,q,l,ip,jq,kl,iq,jl,kp,_⟩ := h
  refine ⟨i,j,k,p,q,l,ip,jq,kl,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro e; subst_vars
    first
    | exact (by decide : true ≠ false) (iq.symm.trans (X.property.1 _ _ (by assumption)))
    | exact (by decide : true ≠ false) (jl.symm.trans (X.property.1 _ _ (by assumption)))
    | exact (by decide : true ≠ false) (kp.symm.trans (X.property.1 _ _ (by assumption)))

variable (X Y : M.Padded r c)
private theorem extend_outside (P : Fin (a+b) → Fin (a+b) → Prop)
    (h : ∀ x y, ¬P (rowLabel b x) (M.colLabel y) →
      (project X).val x y = (project Y).val x y) :
    ∀ u v, ¬P u v → X.val u v = Y.val u v := by
  intro u v hp
  by_cases hi : ∃ i, rowLabel b i = u
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : ∃ j, M.colLabel j = v
    · obtain ⟨j,rfl⟩ := hj
      exact h i j hp
    rw [off_col X v hj,off_col Y v hj]
  rw [off_row X u hi,off_row Y u hi]

theorem four_iff : Switch X.val Y.val ↔ A4 (M.equiv r c X) (M.equiv r c Y) := by
  change _ ↔ A4 (project X) (project Y)
  constructor
  · rintro ⟨u,v,s,t,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄,he⟩
    obtain ⟨⟨i,rfl⟩,⟨p,rfl⟩⟩ := in_support (X:=X) h₁
    obtain ⟨⟨j,rfl⟩,⟨q,rfl⟩⟩ := in_support (X:=X) h₃
    refine ⟨i,j,p,q,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄,?_⟩
    intro x y h
    exact he (rowLabel b x) (M.colLabel y)
      (fun g => h ⟨g.1.imp (row_inj b ·) (row_inj b ·),g.2.imp (M.col_inj ·) (M.col_inj ·)⟩)
  rintro ⟨i,j,p,q,h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄,he⟩
  refine ⟨rowLabel b i,rowLabel b j,M.colLabel p,M.colLabel q,
    h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄,?_⟩
  apply extend_outside X Y
  intro x y h
  exact he x y (fun g => h ⟨g.1.imp (congrArg _) (congrArg _),g.2.imp (congrArg _) (congrArg _)⟩)

theorem six_iff : Triangle X.val Y.val ↔ A6 (M.equiv r c X) (M.equiv r c Y) := by
  change _ ↔ A6 (project X) (project Y)
  constructor
  · rintro ⟨u,v,w,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩
    obtain ⟨⟨i,rfl⟩,⟨q,hq⟩⟩ := in_support (X:=X) h₁
    obtain ⟨⟨j,rfl⟩,⟨l,hl⟩⟩ := in_support (X:=X) h₂
    obtain ⟨⟨k,rfl⟩,⟨p,hp⟩⟩ := in_support (X:=X) h₃
    refine ⟨i,j,k,p,q,l,(M.cross _ _).mp hp.symm,(M.cross _ _).mp hq.symm,
      (M.cross _ _).mp hl.symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [project,hp,hq,hl]; assumption
    intro x y h
    apply he
    intro g
    rw [←hp,←hq,←hl] at g
    have hx := g.1
    rw [hp,hq,hl] at hx
    exact h ⟨hx.imp (row_inj b ·) (Or.imp (row_inj b ·) (row_inj b ·)),
      g.2.1.imp (M.col_inj ·) (Or.imp (M.col_inj ·) (M.col_inj ·)),
      fun hg => g.2.2 ((M.cross _ _).mpr hg)⟩
  rintro ⟨i,j,k,p,q,l,ip,jq,kl,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,he⟩
  have hp := (M.cross _ _).mpr ip
  have hq := (M.cross _ _).mpr jq
  have hl := (M.cross _ _).mpr kl
  simp only [project,←hp,←hq,←hl] at h₁ h₂ h₃ h₄ h₅ h₆ g₁ g₂ g₃ g₄ g₅ g₆
  refine ⟨rowLabel b i,rowLabel b j,rowLabel b k,h₁,h₂,h₃,h₄,h₅,h₆,g₁,g₂,g₃,g₄,g₅,g₆,?_⟩
  apply extend_outside X Y
  intro x y h
  apply he
  intro g
  apply h
  refine ⟨g.1.imp (congrArg _) (Or.imp (congrArg _) (congrArg _)),?_,
    fun e => g.2.2 ((M.cross _ _).mp e)⟩
  rw [hp,hq,hl]
  exact g.2.1.imp (congrArg _) (Or.imp (congrArg _) (congrArg _))
end Q8.Matching
