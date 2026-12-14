import DirectedKTV.FBase

/-! Charge each row step the reciprocal of its number of original red incidences.
The initial source cell identifies the step uniquely, even with repeated rows. -/
noncomputable section
namespace Q8.Rev
open Weighted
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

theorem mass_rows (o : Ordered t D) (rows : Finset (Fin n))
    (use : ∀ i j, H t.fst i j = true → i ∈ rows) :
    mass t D ≤ (rows.card:ℝ) := by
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
    _ ≤ ∑ i : Fin n, if i ∈ rows then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      change (∑ j : Fin n, if redCell t (i,j) then cost t i else 0) ≤ if i ∈ rows then 1 else 0
      by_cases hi : i ∈ rows
      case neg =>
        have hn (j) : ¬redCell t (i,j) := fun hh => hi (use _ _ hh.1)
        simp [hi,hn]
      rw [ite_eq_left hi]
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have le : (#{j : Fin n | redCell t (i,j)} : ℝ) ≤ (deg t i : ℝ) := by
        exact_mod_cast red_bound t i
      unfold cost
      apply le_trans (mul_le_mul_of_nonneg_right le (by positivity))
      by_cases z : (deg t i : ℝ) = 0
      · simp [z]
      rw [mul_inv_cancel₀ z]
    _ = _ := by simp

/-- At most one total unit of reciprocal weight for each specified first row. -/
private theorem unit_row {S : ℕ → Step n}
    (hv : ∀ i < p, Valid t.fst.1.val t.fst.2.val t.fst.1.val (S i))
    (hd : ∀ i < p, ∀ k < i, Apart (S i) (S k)) (x : Fin n) :
    (∑ i ∈ range p, if (S i).t = x then cost t (S i).t else 0) ≤ 1 := by
  let U := (range p).filter fun i => (S i).t = x
  let f := fun i => (S i).src
  have inj : Set.InjOn f U := by
    have aux (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (lt : j < i) (eq : f i = f j) : False := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      have h3 := (mem_filter.mp hj).2
      exact hd i (mem_range.mp h1) j lt _ _ ⟨rfl,.inl rfl⟩ ⟨h2.trans h3.symm,.inl eq⟩
    intro i hi j hj h
    rcases lt_trichotomy i j with l|l|l
    · exact (aux _ _ hj hi l h.symm).elim
    · exact l
    exact (aux _ _ hi hj l h).elim
  have sb : U.image f ⊆ univ.filter (fun j => redCell t (x,j)) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have v := hv i (mem_range.mp h1)
    rw [←h2]
    exact mem_filter.mpr ⟨mem_univ _, (diff_iff _ _ _).mpr v.diff₁,v.old⟩
  have bound : (U.card:ℝ) ≤ (deg t x:ℝ) := by
    exact_mod_cast (card_image_of_injOn inj).ge.trans ((card_le_card sb).trans (red_bound t x))
  rw [← sum_filter]
  change ∑ i ∈ U, cost t (S i).t ≤ 1
  rw [sum_congr (s₂:=U) (g:=fun _ => cost t x) rfl (fun _ h => by rw [(mem_filter.mp h).2]),
    sum_const,nsmul_eq_mul]
  unfold cost
  apply le_trans (mul_le_mul_of_nonneg_right bound (by positivity))
  by_cases z : (deg t x:ℝ) = 0
  · simp [z]
  rw [mul_inv_cancel₀ z]

def toll (n : ℕ) {m : ℕ} {r c : Margin m} (t : Index r c) (s j x y : Fin m) :=
  (2 + (if s=x ∨ s=y then (n:ℝ) else 0)) * (cost t s * cost t j)
def horFee (n : ℕ) {m : ℕ} {r c : Margin m} (t : Index r c) (d : Arc m) (i j : ℕ) :=
  toll n t (d.u i) (d.v j) (d.b j) (d.b (j+1))
def verFee (n : ℕ) {m : ℕ} {r c : Margin m} (t : Index r c) (d : Arc m) (i j : ℕ) :=
  toll n t (d.v j) (d.u i) (d.a i) (d.a (i+1))
def arcFee (n : ℕ) {m : ℕ} {r c : Margin m} (t : Index r c) (d : Arc m) :=
  ∑ i ∈ range d.p, ∑ j ∈ range d.q, (horFee n t d i j + verFee n t d i j)

theorem toll_nn (N : ℕ) (t : Index r c) (s j x y : Fin n) : 0 ≤ toll N t s j x y := by
  unfold toll cost
  split <;> positivity

private theorem unit_fee {S : ℕ → Step n}
    (hv : ∀ i < p, Valid t.fst.1.val t.fst.2.val t.fst.1.val (S i))
    (hd : ∀ i < p, ∀ k < i, Apart (S i) (S k)) (N : ℕ) (x y j : Fin n) :
    (∑ i ∈ range p, toll N t (S i).t j x y) ≤
      (2 * (∑ i ∈ range p, cost t (S i).t) + 2*N) * cost t j := by
  let b (x : Fin n) i := if (S i).t = x then cost t (S i).t else 0
  have q (i) : toll N t (S i).t j x y ≤
      (2 * cost t (S i).t + N * (b x i + b y i)) * cost t j := by
    have hp : 0 ≤ cost t j := by unfold cost; positivity
    have ht : 0 ≤ cost t (S i).t := by unfold cost; positivity
    unfold toll b
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp
    split_ifs <;> first | tauto | nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) ht]
  apply (sum_le_sum (s:=range p) (fun i _ => q i)).trans
  simp only [←sum_mul,sum_add_distrib,←mul_sum]
  have h : (∑ i ∈ range p, b x i) + (∑ i ∈ range p, b y i) ≤ 1+1 :=
    add_le_add (unit_row hv hd x) (unit_row hv hd y)
  apply mul_le_mul_of_nonneg_right _ (by unfold cost; positivity)
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) N)]

private theorem arcFee_le (N : ℕ) (hd : ValidArc t.fst.1.val t.fst.2.val c d) :
    arcFee N t d ≤ (fw t d + bw t d)^2 + 2*N*(fw t d + bw t d) := by
  have hor : (∑ i ∈ range d.p, ∑ j ∈ range d.q, horFee N t d i j) ≤
      (2*fw t d + 2*N)*bw t d := by
    unfold bw
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun j _ => unit_fee hd.steps.forward hd.steps.disjF N (d.b j) (d.b (j+1)) (d.v j)
  have ver : (∑ i ∈ range d.p, ∑ j ∈ range d.q, verFee N t d i j) ≤
      (2*bw t d + 2*N)*fw t d := by
    unfold fw
    rw [mul_sum]
    exact sum_le_sum fun i _ => unit_fee hd.steps.backward hd.steps.disjB N (d.a i) (d.a (i+1)) (d.u i)
  simp only [arcFee,sum_add_distrib]
  linarith only [hor,ver,sq_nonneg (fw t d - bw t d)]

theorem budget (N : ℕ) (o : Ordered t D) (rows : Finset (Fin n))
    (sub : ∀ i j, H t.fst i j = true → i ∈ rows) (le : rows.card ≤ N) :
    (D.map (arcFee N t)).sum ≤ 3*(N:ℝ)^2 := by
  have nn (D' : List (Arc n)) : 0 ≤ mass t D' := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    unfold fw bw cost; positivity
  have go (D' : List (Arc n)) (hs : D' ⊆ D) :
      (D'.map (arcFee N t)).sum ≤ (mass t D')^2 + 2*N*(mass t D') := by
    induction D' with
    | nil => simp [mass]
    | cons a D' ih =>
      have hh := ih (fun _ h => hs (List.mem_cons_of_mem _ h))
      have h0 := arcFee_le N (o.plan.valid a (hs (by simp)))
      have hadd : mass t (a :: D') = fw t a + bw t a + mass t D' := by simp [mass]
      have ha : 0 ≤ fw t a + bw t a := by unfold fw bw cost; positivity
      rw [List.map_cons,List.sum_cons,hadd]
      linarith only [hh,h0,mul_nonneg ha (nn D')]
  have h := (mass_rows o rows sub).trans (show (rows.card:ℝ) ≤ N by exact_mod_cast le)
  apply (go D (List.Subset.refl _)).trans
  nlinarith [nn D]
end Q8.Rev
