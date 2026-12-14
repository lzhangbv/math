import DirectedKTV.Simple
import DirectedKTV.Orbit
import DirectedKTV.Partition
import DirectedKTV.Cancel

/- Construct all walks, including the empty walk at equal endpoints. -/
noncomputable section
namespace Q8.Walk
open Q8.Repair Q8.Incidence Q8.Kernel Q8.Assemble Q8.Orbit Q8.Partition
open DirectedMix Finset
variable {n : ℕ} {r c : Margin n}

def OnEdge (t : Index r c) (e : Endpts r c) :=
  ∃ D, Ordered t D ∧ Witness r c t.fst.1.val t.fst.2.val D e.1.val e.2.val

structure Good (t : Index r c) (p : ℕ → State r c) (l : ℕ) : Prop where
  ends : (p 0,p l) = t.fst
  length : l ≤ 3*(n^2)^2
  simple : Set.InjOn (fun i => (p i,p (i+1))) ↑(range l)
  info : ∀ e ∈ edges p l, OnEdge t e

theorem walk (t : Index r c) : ∃ p l, Good t p l := by
  obtain ⟨D,h⟩ := ordered_exists t (orbit_arc t)
  obtain ⟨P,l,h0,hl,hb,hw,hs⟩ := simple_path h.plan t.fst.1.property t.fst.2.property
  have hx (i : ℕ) (hi : i ≤ l) : Exact r c (P i) := by
    rcases hi.lt_or_eq with hi|rfl
    · exact (hw i hi).1
    · rw [hl]; exact t.fst.2.property
  let q (i : ℕ) : State r c := if hi : i ≤ l then ⟨P i,hx i hi⟩ else t.fst.1
  have eq (i : ℕ) (hi : i ≤ l) : (q i).val = P i := by simp only [q,dite_eq_left hi]
  refine ⟨q,l,⟨Prod.ext (Subtype.ext ((eq 0 (by omega)).trans h0))
    (Subtype.ext ((eq l le_rfl).trans hl)),?_,?_,?_⟩⟩
  · have b : n*(n-1) ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n (Nat.sub_le _ _)
    exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))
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
    refine ⟨D,h,?_⟩
    change Witness _ _ _ _ _ (q i).val (q (i+1)).val
    rw [eq i hi'.le,eq (i+1) hi']
    exact hw i hi'

theorem capacity (t : Index r c) (e : Endpts r c) (h : OnEdge t e) :
    1 ≤ 2*((n^2 : ℕ):ℝ)^2 * (chain r c).P e.1 e.2 := by
  obtain ⟨_,_,hw⟩ := h
  exact cap hw.2.2.1

theorem connect (X Y : State r c) :
    ∃ (p : ℕ → State r c) (l : ℕ), p 0 = X ∧ p l = Y ∧ l ≤ 3*(n^2)^2 ∧
      ∀ i < l, 0 < (chain r c).P (p i) (p (i+1)) := by
  let t : Index r c := ⟨(X,Y),somePsi (X,Y)⟩
  obtain ⟨p,l,h⟩ := walk t
  obtain ⟨hx,hy⟩ := Prod.mk.inj h.ends
  refine ⟨p,l,hx,hy,h.length,?_⟩
  intro i hi
  have he := capacity t (p i,p (i+1)) (h.info _ (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩))
  exact pos_of_mul_pos_right (zero_lt_one.trans_le he) (by positivity)

open Q8.Coding in
def route (make : ∀ (t : Index r c) e, OnEdge t e → ∃ a, Valid a e.1 t) :
    Routes (chain r c) (n^2) (Index r c) := by
  classical
  choose p len h using (walk (r:=r) (c:=c))
  have ex (e : Endpts r c) (t : Index r c) : ∃ a, e ∈ edges (p t) (len t) → Valid a e.1 t := by
    by_cases he : e ∈ edges (p t) (len t)
    · obtain ⟨a,ha⟩ := make t e ((h t).info _ he)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨⟨e.1,e.1.val,e.2.val,∅,0⟩,fun h' => (he h').elim⟩
  choose a ha using ex
  apply routeOfBound p len (fun t => (h t).length) (fun t => (h t).simple)
    (fun t e he => capacity t e ((h t).info e he)) _ den _
    (fun e t => encode e.1 (a e t)) (blocks p len a ha)
  · intro z
    exact ⟨⟨z,somePsi z⟩,(h _).ends⟩
  · intro z t ht
    simp_rw [fun s => (h s).ends] at ht ⊢
    rw [← ht]
    exact multiplicity t.fst
end Q8.Walk
