import DirectedKTV.FBase

/-! Charge each row step the reciprocal of its number of original red incidences.
The initial source cell identifies the step uniquely, even with repeated rows. -/
noncomputable section
namespace Q8.Weighted
open Repair Kernel Incidence Orbit Assemble Partition Finset Intervals Bridge
open DirectedMix.Pairing
open scoped Classical

variable {n p : ℕ} {r c : Margin n} {t : Index r c} {D : List (Arc n)}
variable {d : Arc n} {X Y : Table n}
/-- One distinct source cell per row step, on either arc. -/
private def cells (S : ℕ → Step n) (p : ℕ) :=
  (List.range p).map (fun i => ((S i).t,(S i).src))

private def srcs (d : Arc n) := cells d.S d.p ++ cells d.T d.q

private theorem cells_used {S : ℕ → Step n} {x : Fin n × Fin n}
    (h : x ∈ cells S p) : Uses S p x.1 x.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,rfl,.inl rfl⟩

private theorem srcs_used {x : Fin n × Fin n} (h : x ∈ srcs d) : d.used x.1 x.2 :=
  (List.mem_append.mp h).imp cells_used cells_used

private theorem cells_nodup {S : ℕ → Step n}
    (h : ∀ i < p, ∀ k < i, Apart (S i) (S k)) : (cells S p).Nodup := by
  rw [List.nodup_iff_pairwise_ne,cells,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro k i _ hi hk eq
  obtain ⟨er,ec⟩ := Prod.mk.inj eq
  exact h i (List.mem_range.mp hi) k hk _ _ ⟨rfl,.inl rfl⟩ ⟨er.symm,.inl ec.symm⟩

private theorem srcs_nodup (h : ValidArc X Y c d) : (srcs d).Nodup := by
  refine List.nodup_append.mpr
    ⟨cells_nodup h.steps.disjF,cells_nodup h.steps.disjB,?_⟩
  intro x hx y hy eq
  subst y
  obtain ⟨i,hi,ht⟩ := cells_used hx
  obtain ⟨j,hj,hu⟩ := cells_used hy
  exact h.steps.disjFB i hi j hj _ _ ht hu

private def redCell (t : Index r c) (x : Fin n × Fin n) :=
  H t.fst x.1 x.2 = true ∧ t.fst.1.val x.1 x.2 = true

private theorem red_bound (t : Index r c) (i : Fin n) :
    #{j : Fin n | redCell t (i,j)} ≤ deg t i := by
  let b := colour t.fst (.inl i)
  have hc := Fintype.card_congr (Equiv.sumCompl (fun z => b z = true))
  rw [Fintype.card_sum] at hc
  change Fintype.card (Red b) + Fintype.card (Blue b) =
    Fintype.card (Incidence.D (H t.fst) (.inl i)) at hc
  have bal : Fintype.card (Red b) = Fintype.card (Blue b) :=
    local_balance t.fst (.inl i)
  rw [← Fintype.card_subtype]
  apply le_trans _ (show Fintype.card (Red b) ≤ deg t i by unfold deg; omega)
  let f : {j : Fin n // redCell t (i,j)} → Red b :=
    fun j => ⟨⟨j.val,j.property.1⟩,j.property.2⟩
  apply Fintype.card_le_of_injective f
  intro x y h
  exact Subtype.ext (congrArg (fun z : Red b => z.val.val) h)

private theorem mass_list (t : Index r c) (D : List (Arc n)) :
    mass t D = ((D.flatMap srcs).map (fun x => cost t x.1)).sum := by
  have qr (p : ℕ) (f : ℕ → ℝ) :
      ∑ i ∈ range p, f i = ((List.range p).map f).sum := by
    rw [← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  unfold mass
  induction D with
  | nil => simp
  | cons d D ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,ih]
    simp only [srcs,cells,List.map_append,List.sum_append,List.map_map,fw,bw,qr]
    rfl

theorem mass_le (o : Ordered t D) : mass t D ≤ (n:ℝ) := by
  have h := o.plan
  let l := D.flatMap srcs
  have nd : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine List.pairwise_flatMap.mpr
      ⟨fun d hd => srcs_nodup (h.valid d hd), h.disjoint.imp ?_⟩
    intro d e sep x hx y hy eq
    subst y
    exact sep _ _ (srcs_used hx) (srcs_used hy)
  have sub : l.toFinset ⊆ univ.filter (redCell t) := by
    intro x hx
    obtain ⟨d,hd,hg⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    refine mem_filter.mpr ⟨mem_univ _, (diff_iff t x.1 x.2).mpr
      ((h.valid d hd).diff _ _ (srcs_used hg)), ?_⟩
    have ok {S : ℕ → Step n} {p}
        (f : ∀ i < p, Valid t.fst.1.val t.fst.2.val t.fst.1.val (S i)) (g : x ∈ cells S p) :
        t.fst.1.val x.1 x.2 = true := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
      exact (f i (List.mem_range.mp hi)).old
    exact (List.mem_append.mp hg).elim (ok (h.valid d hd).steps.forward)
      (ok (h.valid d hd).steps.backward)
  rw [mass_list,← List.sum_toFinset _ nd]
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold cost; positivity))
  rw [sum_filter,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      change (∑ j : Fin n, if redCell t (i,j) then cost t i else 0) ≤ 1
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have le : (#{j : Fin n | redCell t (i,j)} : ℝ) ≤ (deg t i : ℝ) := by
        exact_mod_cast red_bound t i
      unfold cost
      apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
      by_cases z : (deg t i : ℝ) = 0
      · simp [z]
      rw [mul_inv_cancel₀ z]
    _ = _ := by simp
end Q8.Weighted
