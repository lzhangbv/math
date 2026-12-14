import DirectedKTV.TightCount
import DirectedKTV.TightPath
import DirectedKTV.RepairFlow
import DirectedKTV.SharpMix

noncomputable section
namespace Q8.Tight
open Repair Kernel Incidence Orbit Partition Sharp Moves DirectedMix Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}

def W (t : Index r c) (x y : State r c) := Hit5 t x.val y.val

theorem trails (t : Index r c) :
    TwoSided.Trail (W t) (3*(n*(n-1))^2/16) t.fst.1 t.fst.2 := by
  obtain ⟨D,h⟩ := ordered_exists t (orbit_arc t)
  obtain ⟨P,l,h0,hl,bd,ok⟩ := Tight.full h
  have hx (i : ℕ) (hi : i ≤ l) : Exact r c (P i) := by
    rcases hi.lt_or_eq with hi|rfl
    · exact (ok i hi).1
    · rw [hl]; exact t.fst.2.property
  let q (i : ℕ) : State r c := if hi : i ≤ l then ⟨P i,hx i hi⟩ else t.fst.1
  have eq (i : ℕ) (hi : i ≤ l) : (q i).val = P i := by simp only [q,dite_eq_left hi]
  refine ⟨q,l,Subtype.ext ((eq 0 (by omega)).trans h0),Subtype.ext ((eq l le_rfl).trans hl),bd,?_⟩
  intro i hi
  unfold W
  rw [eq i hi.le,eq (i+1) hi]
  exact ok i hi

def Tag (x y : State r c) (b : Box n) (i : Index r c) :=
  ∃ a, Valid5 a x y i ∧ a.b = b

theorem local_frames {k : ℕ} {x y : State r c} {p q : Fin k ↪ Fin n}
    (cover : Contains x y p q) :
    TwoSided.Framed wt (fun i => W i x y) (Tag x y) (arrays p ×ˢ arrays q)
      ((Fintype.card (State r c):ℝ)*64) := by
  constructor
  · intro t h
    obtain ⟨a,ha⟩ := h.2.2.2 x.property y.property
    exact ⟨a.b,mem_product.mpr (cover _ ha.1.cover),a,ha,rfl⟩
  intro b _ s hs
  by_cases hh : s.Nonempty
  · obtain ⟨t,ht⟩ := hh
    obtain ⟨fallback,_⟩ := hs t ht
    have ex (i) : ∃ a, i ∈ s → Valid5 a x y i ∧ a.b = b := by
      by_cases hi : i ∈ s
      · obtain ⟨a,h⟩ := hs i hi
        exact ⟨a,fun _ => h⟩
      exact ⟨fallback,fun g => (hi g).elim⟩
    choose a ha using ex
    exact box_load5 _ a b (fun _ hi => (ha _ hi).1) (fun _ hi => (ha _ hi).2)
  rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
  positivity

theorem budget {k : ℕ} (p q : Fin k ↪ Fin n) :
    (((arrays p ×ˢ arrays q).card):ℝ) ≤
      ((Nat.descFactorial 4 k:ℝ)*(n:ℝ)^(4-k))^2 := by
  rw [card_product,sq]
  exact_mod_cast Nat.mul_le_mul (arrays_card p) (arrays_card q)

def Rates (K : Chain (State r c)) :=
    (∀ x y : State r c, Switch x.val y.val → 1 ≤ (n:ℝ)^4 * K.P x y) ∧
    (∀ x y : State r c, Triangle x.val y.val → 1 ≤ 2/3*(n:ℝ)^6 * K.P x y)

theorem pi (K : Chain (State r c)) (hc : Rates K) :
    PI K (4608*(n:ℝ)^10*((n:ℝ)-1)^2) := by
  have le : ((3*(n*(n-1))^2/16:ℕ):ℝ) ≤ 3/16*(n:ℝ)^2*((n:ℝ)-1)^2 := by
    by_cases h : 1 ≤ n
    · have le : 16*((3*(n*(n-1))^2/16:ℕ):ℝ) ≤ 3*((n:ℝ)*((n:ℝ)-1))^2 := by
        have l := Nat.mul_div_le (3*(n*(n-1))^2) 16
        have eq : (((n-1:ℕ)):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub h,Nat.cast_one]
        rw [← eq]
        exact_mod_cast l
      linarith only [le]
    have en : n = 0 := by omega
    simp [en]
  rw [show 4608*(n:ℝ)^10*((n:ℝ)-1)^2 =
    3/16*(n:ℝ)^2*((n:ℝ)-1)^2 * (24576*(n:ℝ)^8) by ring]
  apply TwoSided.poincare K wt (fun t => t.fst.1) (fun t => t.fst.2) W
    (fun i => by unfold wt; positivity) demand _ _ _ le trails _ (by positivity)
  intro x y h
  obtain ⟨i,hi⟩ := h
  have hp := K.nn x y
  let N := (Fintype.card (State r c):ℝ)
  have np : 0 ≤ N := Nat.cast_nonneg _
  rcases hi.2.2.1 with sw|tr
  · obtain ⟨p,q,h⟩ := two (U:=x) (V:=y) sw
    refine ⟨_,_,_,_,local_frames h,?_⟩
    have b := budget p q
    rw [show Nat.descFactorial 4 2 = 12 by decide,show 4-2=2 by decide] at b
    push_cast at b
    apply (mul_le_mul_of_nonneg_right b (show 0 ≤ N*64 by positivity)).trans
    apply (le_mul_of_one_le_right (by positivity) (hc.1 _ _ sw)).trans
    change _ ≤ N * _ * _
    have hn : 0 ≤ N*(n:ℝ)^8*K.P x y := by positivity
    unfold N at *
    linarith only [hn]
  · obtain ⟨p,q,h⟩ := three (U:=x) (V:=y) tr
    refine ⟨_,_,_,_,local_frames h,?_⟩
    have b := budget p q
    rw [show Nat.descFactorial 4 3 = 24 by decide,show 4-3=1 by decide] at b
    push_cast at b
    apply (mul_le_mul_of_nonneg_right b (show 0 ≤ N*64 by positivity)).trans
    apply (le_mul_of_one_le_right (by positivity) (hc.2 _ _ tr)).trans
    unfold N
    exact le_of_eq (by ring)
end Q8.Tight
