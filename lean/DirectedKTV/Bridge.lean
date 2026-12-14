import DirectedKTV.Grid
import DirectedKTV.Repair

/-!
# From two-sided grid paths to repaired sequences of matrices

The list below traverses one active circuit, keeping a repaired companion for
each plus corner. Adjacent repaired matrices are at Hamming distance at most
eight. Implementing these short connections by chain moves is a separate step.
-/

namespace Q8.Bridge
open Grid Repair

variable {n p q : ℕ} {r c : Margin n} {X Y : Table n}
variable {a b : ℕ → Fin n} {Z : Corner → Table n}

def Inside (p q : ℕ) (u : Corner) := u.1 ≤ p ∧ u.2 ≤ q

theorem bounds {e : Edge} (h : IsEdge p q e) :
    Inside p q e.1 ∧ Inside p q e.2 := by
  rcases h with ⟨i,hi,j,hj,rfl|rfl⟩ | ⟨i,hi,j,hj,rfl|rfl⟩ <;>
    simp only [Inside] <;> omega

private theorem coords {i j : ℕ} {e : Edge} (h : Side i j e) :
    (e.1.1 = i ∨ e.1.1 = i+1) ∧ (e.1.2 = j ∨ e.1.2 = j+1) := by
  rcases h with (rfl|rfl) | (rfl|rfl) | (rfl|rfl) | (rfl|rfl) <;> simp

/-- Two plus corners of edges in one square are at most two grid steps apart. -/
theorem share_ham (unit : ∀ e, IsEdge p q e → ham (Z e.1) (Z e.2) ≤ 2)
    {e f : Edge} (h : Share p q e f) : ham (Z e.1) (Z f.1) ≤ 4 := by
  obtain ⟨i,hi,j,hj,he,hf⟩ := h
  obtain ⟨h1,h2⟩ := coords he
  obtain ⟨h3,h4⟩ := coords hf
  let w : Corner := (e.1.1,f.1.2)
  have hu : ham (Z e.1) (Z w) ≤ 2 := by
    by_cases same : e.1.2 = f.1.2
    · have heq : e.1 = w := Prod.ext rfl same
      rw [heq, ham_self]; decide
    refine unit (e.1,w) (.inr ⟨e.1.1, by omega, j, hj, ?_⟩)
    rcases h2 with h2 | h2
    · exact .inl (Prod.ext (Prod.ext rfl h2) (Prod.ext rfl (show f.1.2 = j+1 by omega)))
    · exact .inr (Prod.ext (Prod.ext rfl h2) (Prod.ext rfl (show f.1.2 = j by omega)))
  have hv : ham (Z w) (Z f.1) ≤ 2 := by
    by_cases same : e.1.1 = f.1.1
    · have heq : w = f.1 := Prod.ext same rfl
      rw [heq, ham_self]; decide
    refine unit (w,f.1) (.inl ⟨i, hi, f.1.2, by omega, ?_⟩)
    rcases h3 with h3 | h3
    · exact .inr (Prod.ext (Prod.ext (show e.1.1 = i+1 by omega) rfl) (Prod.ext h3 rfl))
    · exact .inl (Prod.ext (Prod.ext (show e.1.1 = i by omega) rfl) (Prod.ext h3 rfl))
  exact (ham_tri _ _ _).trans (Nat.add_le_add hu hv)

/-- A repaired state and the record used to encode its outgoing connector. -/
structure Record (r c : Margin n) (X Y : Table n) (Z : Corner → Table n)
    (e : Edge) (B W : Table n) : Prop where
  state : Exact r c B
  partner : Exact r c W
  near : ham B (Z e.1) ≤ 2
  minus : ham W (companion X Y (Z e.2)) ≤ 2
  mask : ham W (companion X Y (Z e.1)) ≤ 4
  connector : ∀ U, ham U B ≤ 8 → ham U (Z e.1) ≤ 10

def RepairedPath (r c : Margin n) (X Y : Table n) (p q : ℕ)
    (Z : Corner → Table n) : Prop :=
  ∃ (l : List Edge) (B W : Edge → Table n),
    l.length ≤ p*q+1 ∧ l.head? = some entrance ∧ l.getLast? = some (exitEdge p q) ∧
    l.IsChain (Share p q) ∧
    (∀ e ∈ l, IsEdge p q e ∧ Record r c X Y Z e (B e) (W e)) ∧
    (l.map B).head? = some (Z (0,0)) ∧ (l.map B).getLast? = some (Z (p,q)) ∧
    (l.map B).IsChain (fun A A' => ham A A' ≤ 8)

/-- Transfer the exact grid theorem to the raw matrix grid. -/
theorem repaired_path (hp : 0 < p) (hq : 0 < q)
    (hX : Exact r c X) (hY : Exact r c Y)
    (hs : a 0 = b 0) (ht : a p = b q)
    (ha : ∀ i ≤ p, c (a 0) ≤ c (a i) ∧ c (a i) ≤ c (a p))
    (hb : ∀ j ≤ q, c (b 0) ≤ c (b j) ∧ c (b j) ≤ c (b q))
    (raw : ∀ u, Inside p q u → Raw r c (Z u) (a u.1) (b u.2) ∧ Compatible X Y (Z u))
    (unit : ∀ e, IsEdge p q e → ham (Z e.1) (Z e.2) ≤ 2) :
    RepairedPath r c X Y p q Z := by
  obtain ⟨l,hl,hstart,hend,hgood,hchain⟩ := two_sided_grid_path hp hq
    (fun i => c (a i)) (fun j => c (b j)) (congrArg c hs) (congrArg c ht) ha hb
  have one (e : Edge) : ∃ P : Table n × Table n, e ∈ l →
      Record r c X Y Z e P.1 P.2 ∧ (a e.1.1 = b e.1.2 → P.1 = Z e.1) := by
    by_cases h : e ∈ l
    · obtain ⟨he,hplus,hminus⟩ := hgood e h
      obtain ⟨hu,hv⟩ := bounds he
      obtain ⟨B,hB,db,idB⟩ := repair (raw e.1 hu).1 hplus
      obtain ⟨hz,hc⟩ := raw e.2 hv
      obtain ⟨W,hW,dw,_⟩ := repair (companion_raw hX hY hz hc) hminus
      refine ⟨(B,W), fun _ => ⟨⟨hB,hW,db,dw,?_,fun _ hU => connector_mask hU db⟩,idB⟩⟩
      have htri := ham_tri W (companion X Y (Z e.2)) (companion X Y (Z e.1))
      rw [companion_ham, ham_symm (Z e.2)] at htri
      have du := unit e he
      change ham W _ ≤ 4
      omega
    · exact ⟨(X,Y),fun hm => (h hm).elim⟩
  obtain ⟨P,good⟩ := Classical.axiomOfChoice one
  let B := fun e => (P e).1
  let W := fun e => (P e).2
  refine ⟨l,B,W,hl,hstart,hend,hchain,fun e he => ⟨(hgood e he).1,(good e he).1⟩,?_,?_,?_⟩
  · rw [List.head?_map, hstart]
    exact congrArg some ((good _ (List.mem_of_head? hstart)).2 hs)
  · rw [List.getLast?_map, hend]
    exact congrArg some ((good _ (List.mem_of_getLast? hend)).2 ht)
  · apply (List.isChain_map B).mpr
    apply List.IsChain.imp_of_mem_imp _ hchain
    intro e f he hf hshare
    have hleft : ham (B e) (Z e.1) ≤ 2 := (good e he).1.near
    have hright : ham (Z f.1) (B f) ≤ 2 := by
      rw [ham_symm]; exact (good f hf).1.near
    have hmid := share_ham unit hshare
    have h1 := ham_tri (B e) (Z e.1) (B f)
    have h2 := ham_tri (Z e.1) (Z f.1) (B f)
    change ham (B e) (B f) ≤ 8
    omega

end Q8.Bridge
