import DirectedKTV.Assemble
/-! Count both cells of every row step, without counting a cell twice. -/
namespace Q8.Half
open Grid Bridge Intervals Repair Moves Classical Assemble
variable {n p : ℕ} {r c : Margin n} {X Y : Table n} {d : Arc n} {D : List (Arc n)}
private def cells (z : Bool) (S : ℕ → Step n) (p : ℕ) :=
  (List.range p).map (fun i => ((S i).t,if z then (S i).src else (S i).dst))

private def srcs (z : Bool) (d : Arc n) := cells z d.S d.p ++ cells z d.T d.q

variable {z : Bool}
private theorem cells_used {S : ℕ → Step n} {x : Fin n × Fin n}
    (h : x ∈ cells z S p) : Uses S p x.1 x.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  refine ⟨i,List.mem_range.mp hi,rfl,?_⟩
  cases z <;> simp

private theorem srcs_used {x : Fin n × Fin n} (h : x ∈ srcs z d) : d.used x.1 x.2 :=
  (List.mem_append.mp h).imp cells_used cells_used

private theorem cells_nodup {S : ℕ → Step n}
    (h : ∀ i < p, ∀ k < i, Apart (S i) (S k)) : (cells z S p).Nodup := by
  rw [List.nodup_iff_pairwise_ne,cells,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro k i _ hi hk eq
  obtain ⟨er,ec⟩ := Prod.mk.inj eq
  cases z
  · exact h i (List.mem_range.mp hi) k hk _ _ ⟨rfl,.inr rfl⟩ ⟨er.symm,.inr ec.symm⟩
  · exact h i (List.mem_range.mp hi) k hk _ _ ⟨rfl,.inl rfl⟩ ⟨er.symm,.inl ec.symm⟩

private theorem srcs_nodup (h : ValidArc X Y c d) : (srcs z d).Nodup := by
  refine List.nodup_append.mpr
    ⟨cells_nodup h.steps.disjF,cells_nodup h.steps.disjB,?_⟩
  intro x hx y hy eq
  subst y
  obtain ⟨i,hi,ht⟩ := cells_used hx
  obtain ⟨j,hj,hu⟩ := cells_used hy
  exact h.steps.disjFB i hi j hj _ _ ht hu

theorem one_side (z : Bool) (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y) :
    steps D ≤ ((Finset.univ : Finset (Fin n)).offDiag.filter (fun e => X e.1 e.2 = z)).card := by
  let l := D.flatMap (srcs z)
  have nd : l.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine List.pairwise_flatMap.mpr
      ⟨fun d hd => srcs_nodup (h.valid d hd), h.disjoint.imp ?_⟩
    intro d e sep x hx y hy eq
    subst y
    exact sep _ _ (srcs_used hx) (srcs_used hy)
  have len : l.length = steps D := by
    simp only [l,List.length_flatMap,steps,srcs,cells,List.length_append,List.length_map,List.length_range]
    rfl
  have sub : l.toFinset ⊆ ((Finset.univ : Finset (Fin n)).offDiag.filter (fun e => X e.1 e.2 = z)) := by
    intro x hx
    obtain ⟨d,hd,hg⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    rotate_left
    ·
      have ok {S : ℕ → Step n} {p} (f : ∀ i < p, Valid X Y X (S i)) (g : x ∈ cells z S p) :
          X x.1 x.2 = z := by
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp g
        have hh := f i (List.mem_range.mp hi)
        cases z
        · exact hh.new
        · exact hh.old
      exact (List.mem_append.mp hg).elim (ok (h.valid d hd).steps.forward)
        (ok (h.valid d hd).steps.backward)
    have diff := (h.valid d hd).diff _ _ (srcs_used hg)
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,?_⟩
    intro he
    rw [he,hX.diag,hY.diag] at diff
    contradiction
  have sz := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd,len] at sz
  exact sz

theorem double_steps (h : Plan X Y c D) (hX : Exact r c X) (hY : Exact r c Y) :
    2 * steps D ≤ n*(n-1) := by
  have bound := Nat.add_le_add (one_side true h hX hY) (one_side false h hX hY)
  have sum := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin n)).offDiag)
    (fun e => X e.1 e.2 = true)
  simp only [Bool.not_eq_true] at sum
  rw [sum,Finset.offDiag_card] at bound
  simpa [Nat.mul_sub,Nat.two_mul] using bound
end Q8.Half
