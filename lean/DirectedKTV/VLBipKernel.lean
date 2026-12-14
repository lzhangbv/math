import DirectedKTV.VLKernel
import DirectedKTV.BipKernel

/-! ## The explicit lazy rectangle experiment of Rev1 §6.2

Each selected rectangle has two possible orders of the disjoint matchings.
On an alternating rectangle exactly one order succeeds, while on a rejected
rectangle both orders hold. The resulting chain is identical to the one
which first tosses a fair coin and then flips an alternating rectangle. -/
noncomputable section
namespace Q8.Rev.Swap
open Kernel Repair Unified Finset
open scoped Classical

variable {n : ℕ} {r c : Margin n}
abbrev Orders (u v : Pick n 2) := Pair ↥u.val ↥v.val
abbrev offer (u v : Pick n 2) (g : Orders u v) : Ticket n 2 := ⟨(u,v),g⟩

def alternating (u v : Pick n 2) (A : State r c) :=
  ∃ g : Orders u v, Ready (offer u v g) A

theorem alternating_iff (s : Bip.Shores r c) (u v : Pick n 2)
    (hu : u.val ⊆ s.U) (hv : v.val ⊆ s.V) (A : State r c) :
    alternating u v A ↔ ∃ g : Orders u v,
      (∀ i j, old (offer u v g) i j → A.val i j = true) ∧
      (∀ i j, new (offer u v g) i j → A.val i j = false) := by
  refine exists_congr fun g => Bip.ready_iff s ?_ A
  exact (Bip.mem s _).mpr ⟨hu,hv⟩

/-- On the nonholding branch, exchange the occupied and unoccupied matchings
when the rectangle is alternating. Otherwise the graph stays unchanged. -/
def flip (u v : Pick n 2) (A : State r c) : State r c :=
  if h : alternating u v A then run (offer u v (Classical.choose h)) A else A

private def opposite {u v : Pick n 2} (g : Orders u v) : Orders u v :=
  ⟨(g.val.2,g.val.1),fun i => (g.property i).symm⟩

private theorem orders {u v : Pick n 2} (g : Orders u v) :
    g ≠ opposite g ∧ (univ : Finset (Orders u v)) = {g,opposite g} := by
  have ne : g ≠ opposite g := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ↥u.val by
      rw [side_card]; decide)
    intro e
    exact g.property i (congrArg (fun x : Orders u v => x.val.1 i) e)
  refine ⟨ne,(eq_univ_of_card _ ?_).symm⟩
  rw [card_pair ne,pair_count,pairs_two]

private theorem opposite_reject {u v : Pick n 2} {A : State r c} {g : Orders u v}
    (hg : Ready (offer u v g) A) : run (offer u v (opposite g)) A = A := by
  apply reverse_run (p:=offer u v g)
  rw [Ne,J.stays_iff (by decide : 0 < 2),J.rejected_iff]
  exact not_not.mpr hg

theorem flip_eq {u v : Pick n 2} {A : State r c} {g : Orders u v}
    (hg : Ready (offer u v g) A) : (flip u v A).val = update (offer u v g) A := by
  have h : alternating u v A := ⟨g,hg⟩
  have e : Classical.choose h = g := by
    have z := mem_univ (Classical.choose h)
    rw [(orders g).2,mem_insert,mem_singleton] at z
    apply z.resolve_right
    intro eq
    have a := Classical.choose_spec h
    rw [eq] at a
    exact ((J.rejected_iff _ _).mp ((J.stays_iff (by decide : 0 < 2) _ _).mp
      (opposite_reject hg))) a
  rw [flip,dite_eq_left h,e,run,dite_eq_left hg]

theorem two_orders (u v : Pick n 2) (A B : State r c) :
    (∑ g : Orders u v, if run (offer u v g) A = B then (1:ℝ) else 0) =
      (if A = B then 1 else 0) + (if flip u v A = B then 1 else 0) := by
  by_cases h : alternating u v A
  · obtain ⟨g,hg⟩ := h
    have e : flip u v A = run (offer u v g) A := by
      apply Subtype.ext
      rw [flip_eq hg,run,dite_eq_left hg]
    rw [(orders g).2,sum_pair (orders g).1,opposite_reject hg,e,add_comm]
  have ho (g : Orders u v) : run (offer u v g) A = A := by
    rw [J.stays_iff (by decide : 0 < 2),J.rejected_iff]
    exact fun hg => h ⟨g,hg⟩
  simp only [ho,sum_const,card_univ,Orders,pair_count,pairs_two,two_smul,flip,dite_eq_right h]

def rows (s : Bip.Shores r c) := J.picks 2 (Bip.indicator s.U)
def cols (s : Bip.Shores r c) := J.picks 2 (Bip.indicator s.V)

@[simp] theorem rows_card (s : Bip.Shores r c) : (rows s).card = s.U.card.choose 2 := by
  rw [rows,J.picks_card,Bip.active_indicator]
@[simp] theorem cols_card (s : Bip.Shores r c) : (cols s).card = s.V.card.choose 2 := by
  rw [cols,J.picks_card,Bip.active_indicator]

def average {α : Type} (t : Finset α) (f : α → ℝ) : ℝ :=
  (∑ i ∈ t, f i) / t.card

private theorem avg_affine {α : Type} {t : Finset α} (ht : 0 < t.card)
    (a : ℝ) (f : α → ℝ) :
    average t (fun x => (a + f x) / 2) = (a + average t f) / 2 := by
  have hn : (t.card:ℝ) ≠ 0 := by positivity
  simp only [average,div_eq_mul_inv,←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
  field_simp

/-- Independent uniform choices from both full shores, including isolates. -/
def attempt (s : Bip.Shores r c) (A B : State r c) : ℝ :=
  if s.U.card < 2 ∨ s.V.card < 2 then (if A = B then 1 else 0) else
    average (rows s) fun u => average (cols s) fun v =>
      if flip u v A = B then 1 else 0

def probability (s : Bip.Shores r c) (A B : State r c) : ℝ :=
  ((if A = B then 1 else 0) + attempt s A B) / 2

private theorem ticket_draw (s : Bip.Shores r c) (A B : State r c) :
    (Bip.chain s).P A B =
      J.draw 2 (Bip.indicator s.U) (Bip.indicator s.V) (if A = B then 1 else 0)
        (fun p => if run p A = B then 1 else 0) := by
  rw [J.draw_eq (.inl rfl),sum_boole]
  rfl

theorem probability_eq (s : Bip.Shores r c) (A B : State r c) :
    probability s A B = (Bip.chain s).P A B := by
  rw [probability,attempt,ticket_draw,J.draw,Bip.active_indicator,Bip.active_indicator]
  by_cases h : s.U.card < 2 ∨ s.V.card < 2
  · rw [ite_eq_left h,ite_eq_left h]
    ring
  rw [ite_eq_right h,ite_eq_right h]
  push Not at h
  have hr : 0 < (rows s).card := by rw [rows_card]; exact Nat.choose_pos h.1
  have hc : 0 < (cols s).card := by rw [cols_card]; exact Nat.choose_pos h.2
  rw [←avg_affine hr]
  simp_rw [←avg_affine hc]
  unfold rows cols average
  simp_rw [pair_count,pairs_two,Nat.cast_ofNat]
  apply congrArg (fun w : ℝ => w / _)
  refine sum_congr rfl fun u _ => ?_
  apply congrArg (fun w : ℝ => w / _)
  refine sum_congr rfl fun v _ => ?_
  rw [←two_orders]

def chain (s : Bip.Shores r c) : DirectedMix.Chain (State r c) where
  P := probability s
  symm := by
    intro A B
    rw [probability_eq,probability_eq]
    exact (Bip.chain s).symm _ _
  row := by
    intro A
    simp only [probability_eq]
    exact (Bip.chain s).row _
  nn := by
    intro A B
    rw [probability_eq]
    exact (Bip.chain s).nn _ _
  hold := by
    intro A
    rw [probability_eq]
    exact (Bip.chain s).hold _

theorem chain_eq (s : Bip.Shores r c) : chain s = Bip.chain s := by
  unfold chain Bip.chain
  congr 1
  funext A B
  exact probability_eq s A B

end Q8.Rev.Swap
