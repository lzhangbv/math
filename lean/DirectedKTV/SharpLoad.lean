import DirectedKTV.PaneCount
import DirectedKTV.Reduced
import DirectedKTV.ReducedRates
noncomputable section
namespace Q8.Sharp
open Repair Kernel Incidence Orbit Partition DirectedMix Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n}
structure Good (t : Index r c) (p : ℕ → State r c) (l : ℕ) : Prop where
  ends : (p 0,p l) = t.fst
  length : l ≤ 3*n^4/4
  simple : Set.InjOn (fun i => (p i,p (i+1))) ↑(range l)
  info : ∀ e ∈ edges p l, Hit t e.1.val e.2.val

theorem walk (t : Index r c) : ∃ p l, Good t p l := by
  obtain ⟨D,h⟩ := ordered_exists t (orbit_arc t)
  obtain ⟨O,k,ho,he,bd,hu⟩ := full h
  obtain ⟨P,l,h0,hl,hb,hw',hs⟩ := erase_loops O k
  rw [ho] at h0
  rw [he] at hl
  have hw (i : ℕ) (hi : i < l) : Hit t (P i) (P (i+1)) := by
    have hm := hw' (P i,P (i+1)) (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
    obtain ⟨j,hj,eq⟩ := mem_image.mp hm
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [← a,← b]
    exact hu j (mem_range.mp hj)
  have hx (i : ℕ) (hi : i ≤ l) : Exact r c (P i) := by
    rcases hi.lt_or_eq with hi|rfl
    · exact (hw i hi).1
    · rw [hl]; exact t.fst.2.property
  let q (i : ℕ) : State r c := if hi : i ≤ l then ⟨P i,hx i hi⟩ else t.fst.1
  have eq (i : ℕ) (hi : i ≤ l) : (q i).val = P i := by simp only [q,dite_eq_left hi]
  refine ⟨q,l,⟨Prod.ext (Subtype.ext ((eq 0 (by omega)).trans h0))
    (Subtype.ext ((eq l le_rfl).trans hl)),?_,?_,?_⟩⟩
  · exact hb.trans bd
  · intro i hi j hj he
    apply hs hi hj
    have i' := mem_range.mp hi
    have j' := mem_range.mp hj
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    change (P i,P (i+1)) = (P j,P (j+1))
    rw [← eq i i'.le,← eq j j'.le,← eq (i+1) i',← eq (j+1) j',he₁,he₂]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    have hi' := mem_range.mp hi
    change Hit t (q i).val (q (i+1)).val
    rw [eq i hi'.le,eq (i+1) hi']
    exact hw i hi'


structure Flow (r c : Margin n) where
  p : Index r c → ℕ → State r c
  len : Index r c → ℕ
  ok : ∀ t, Good t (p t) (len t)

def flow (r c : Margin n) : Flow r c := by
  choose p l h using (walk (r:=r) (c:=c))
  exact ⟨p,l,h⟩

def Flow.used (F : Flow r c) (t : Index r c) := edges (F.p t) (F.len t)
def Flow.load (F : Flow r c) (e : Endpts r c) := ∑ t with e ∈ F.used t, wt t

theorem cap_two (hn : 3 ≤ n) {U V : State r c} (h : Moves.Switch U.val V.val) :
    1 ≤ (n:ℝ)^4 * (Reduced.chain r c).P U V := by
  have hp : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hc : 2 * (n.choose 2:ℝ) ≤ (n:ℝ)^2 := by
    have l := Nat.descFactorial_le_pow n 2
    rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 2 = 2 by decide] at l
    exact_mod_cast l
  have le : 4*(n.choose 2:ℝ)^2 ≤ (n:ℝ)^4 := by
    have g := pow_le_pow_left₀ (by positivity) hc 2
    nlinarith only [g]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Reduced.switch_lower h) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact le

theorem cap_three (hn : 3 ≤ n) {U V : State r c} (h : Moves.Triangle U.val V.val) :
    1 ≤ (2/3)*(n:ℝ)^6 * (Reduced.chain r c).P U V := by
  have hp : 0 < (n.choose 3:ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hc : 6 * (n.choose 3:ℝ) ≤ (n:ℝ)^3 := by
    have l := Nat.descFactorial_le_pow n 3
    rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 3 = 6 by decide] at l
    exact_mod_cast l
  have le : 24*(n.choose 3:ℝ)^2 ≤ 2/3*(n:ℝ)^6 := by
    have g := pow_le_pow_left₀ (by positivity) hc 2
    nlinarith only [g]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Reduced.triangle_lower h) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact le

theorem load_bound (hn : 3 ≤ n) (F : Flow r c) (e : Endpts r c) :
    F.load e ≤ (Fintype.card (State r c):ℝ) * (49152*(n:ℝ)^8) *
      (Reduced.chain r c).P e.1 e.2 := by
  let S := univ.filter (fun t => e ∈ F.used t)
  let N := (Fintype.card (State r c):ℝ)
  let P := (Reduced.chain r c).P e.1 e.2
  have pn : 0 ≤ P := (Reduced.chain r c).nn _ _
  have val (t) (h : t ∈ S) : Hit t e.1.val e.2.val :=
    (F.ok t).info e (mem_filter.mp h).2
  have record (t) (h : t ∈ S) : ∃ a, Valid a e.1 e.2 t :=
    (val t h).2.2.2 e.1.property e.2.property
  change ∑ t ∈ S, wt t ≤ N * _ * P
  by_cases hs : S.Nonempty
  · obtain ⟨t,ht⟩ := hs
    rcases (val t ht).2.2.1 with sw|tri
    · have h := count S record (two sw)
      rw [show Nat.descFactorial 4 2 = 12 by decide,show 4-2 = 2 by decide] at h
      push_cast at h
      apply h.trans
      apply (le_mul_of_one_le_right (by positivity) (cap_two hn sw)).trans
      change N * 128 * (12*(n:ℝ)^2)^2 * ((n:ℝ)^4 * P) ≤ _
      have nn : 0 ≤ N * (n:ℝ)^8 * P := by unfold N;positivity
      linarith only [nn]
    · have h := count S record (three tri)
      rw [show Nat.descFactorial 4 3 = 24 by decide,show 4-3 = 1 by decide] at h
      push_cast at h
      apply h.trans
      apply (le_mul_of_one_le_right (by positivity) (cap_three hn tri)).trans
      unfold N P
      exact le_of_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  unfold N
  positivity
end Q8.Sharp
