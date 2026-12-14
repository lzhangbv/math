import DirectedKTV.Bridge

/-!
# Row-step prefixes on an active alternating circuit

The input is an exact matrix at the start of the active circuit and two
sequences of row steps on distinct cells of X △ Y. Forward steps move a one
from aᵢ to aᵢ₊₁. Backward steps move it from bⱼ₊₁ to bⱼ. Repetition of a row
or a column label is allowed. We derive the raw imbalance and the unit-edge
distance directly from these operations.
-/

namespace Q8.Intervals
open Repair Grid Bridge

variable {n p q : ℕ} {r c : Margin n} {X Y A : Table n}

structure Step (n : ℕ) where
  t : Fin n
  src : Fin n
  dst : Fin n

def Step.run (s : Step n) (A : Table n) := move A s.t s.src s.dst

def Step.touches (s : Step n) (i j : Fin n) :=
  i = s.t ∧ (j = s.src ∨ j = s.dst)

def Apart (s u : Step n) := ∀ i j, s.touches i j → ¬u.touches i j

structure Valid (X Y A : Table n) (s : Step n) : Prop where
  off : s.t ≠ s.dst
  old : A s.t s.src = true
  new : A s.t s.dst = false
  diff₁ : X s.t s.src ≠ Y s.t s.src
  diff₂ : X s.t s.dst ≠ Y s.t s.dst

def pre (S : ℕ → Step n) (A : Table n) : ℕ → Table n
  | 0 => A
  | i+1 => (S i).run (pre S A i)

variable {s u : Step n} {S T : ℕ → Step n}

theorem Apart.symm (h : Apart s u) : Apart u s := fun i j hu hs => h i j hs hu

private theorem untouched (A : Table n) {i j : Fin n} (h : ¬s.touches i j) :
    s.run A i j = A i j := by
  by_cases hi : i = s.t
  · have hx : j ≠ s.src := fun he => h ⟨hi, .inl he⟩
    have hy : j ≠ s.dst := fun he => h ⟨hi, .inr he⟩
    simp [Step.run, move, hi, hx, hy]
  · simp [Step.run, move, hi]

private theorem touched (A B : Table n) {i j : Fin n} (h : s.touches i j) :
    s.run A i j = s.run B i j := by
  rcases h with ⟨rfl,rfl|rfl⟩ <;> simp [Step.run, move]

theorem commute (h : Apart s u) (A : Table n) :
    s.run (u.run A) = u.run (s.run A) := by
  funext i j
  by_cases ht : s.touches i j
  · rw [untouched _ (h i j ht)]
    exact touched _ _ ht
  · rw [untouched _ ht]
    by_cases hu : u.touches i j
    · exact touched _ _ hu
    · rw [untouched _ hu, untouched _ hu, untouched _ ht]

private theorem through_pre (A : Table n) (h : ∀ k < p, Apart s (S k)) :
    pre S (s.run A) p = s.run (pre S A p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [pre]
    rw [ih (fun k hk => h k (by omega)), commute (h p (by omega))]

private theorem Valid.stable (hv : Valid X Y A s) (h : Apart s u) :
    Valid X Y (u.run A) s := by
  refine ⟨hv.off, ?_, ?_, hv.diff₁, hv.diff₂⟩
  · rw [untouched _ (h _ _ ⟨rfl, .inl rfl⟩), hv.old]
  · rw [untouched _ (h _ _ ⟨rfl, .inr rfl⟩), hv.new]

private theorem Valid.pre (hv : Valid X Y A s) (h : ∀ k < p, Apart s (S k)) :
    Valid X Y (Intervals.pre S A p) s := by
  induction p with
  | zero => exact hv
  | succ p ih =>
    exact (ih (fun k hk => h k (by omega))).stable (h p (by omega))

theorem Valid.ne (hv : Valid X Y A s) : s.src ≠ s.dst := by
  intro he
  have h := hv.old
  rw [he,hv.new] at h
  contradiction

theorem Valid.distance (hv : Valid X Y A s) : ham (s.run A) A = 2 :=
  move_ham hv.ne hv.old hv.new

/-- One row step changes the excess/shortage by its signed contribution.
The last identity is an equality of natural numbers without truncation. -/
private theorem Valid.transfer {x y x' y' : Fin n}
    (hv : Valid X Y A s) (hz : Raw r c A x y) (hc : Compatible X Y A)
    (delta : ∀ j, hit x j + hit s.dst j + hit y' j = hit x' j + hit s.src j + hit y j) :
    Raw r c (s.run A) x' y' ∧ Compatible X Y (s.run A) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i = s.t
    · subst i
      simp [Step.run,move,hv.off,hz.diag]
    · simp [Step.run,move,hi,hz.diag]
  · intro i
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun j _ => move_cell hv.ne hv.old hv.new i j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel, sum_hit] at he
    exact (Nat.add_right_cancel he).trans (hz.rows i)
  · intro j
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => move_cell hv.ne hv.old hv.new i j)
    simp only [Finset.sum_add_distrib, sum_at] at he
    change col (s.run A) j + hit s.src j = col A j + hit s.dst j at he
    have hd := delta j
    have hp := hz.cols j
    omega
  · intro i j hij
    have hout : ¬s.touches i j := by
      rintro ⟨rfl,rfl|rfl⟩
      · exact hv.diff₁ hij
      · exact hv.diff₂ hij
    rw [untouched _ hout, hc i j hij]

/-- Legal row steps using distinct cells of the original difference set. -/
structure Circuit (X Y A : Table n) (p q : ℕ) (S T : ℕ → Step n) : Prop where
  forward : ∀ i < p, Valid X Y A (S i)
  backward : ∀ j < q, Valid X Y A (T j)
  disjF : ∀ i < p, ∀ k < i, Apart (S i) (S k)
  disjB : ∀ j < q, ∀ k < j, Apart (T j) (T k)
  disjFB : ∀ i < p, ∀ j < q, Apart (S i) (T j)

def table (A : Table n) (S T : ℕ → Step n) (u : Corner) : Table n :=
  pre T (pre S A u.1) u.2

theorem Circuit.horizontal (h : Circuit X Y A p q S T) (i j : ℕ) (hi : i < p) (hj : j ≤ q) :
    table A S T (i+1,j) = (S i).run (table A S T (i,j)) ∧
      Valid X Y (table A S T (i,j)) (S i) := by
  refine ⟨through_pre _ (fun k hk => h.disjFB i hi k (by omega)), ?_⟩
  exact ((h.forward i hi).pre (h.disjF i hi)).pre (fun k hk => h.disjFB i hi k (by omega))

theorem Circuit.vertical (h : Circuit X Y A p q S T) (i j : ℕ) (hi : i ≤ p) (hj : j < q) :
    table A S T (i,j+1) = (T j).run (table A S T (i,j)) ∧
      Valid X Y (table A S T (i,j)) (T j) := by
  refine ⟨rfl, ?_⟩
  exact ((h.backward j hj).pre (S := S) (p := i)
    (fun k hk => (h.disjFB k (by omega) j hj).symm)).pre (h.disjB j hj)

theorem Circuit.unit (h : Circuit X Y A p q S T) (e : Edge) (he : IsEdge p q e) :
    ham (table A S T e.1) (table A S T e.2) ≤ 2 := by
  rcases he with ⟨i,hi,j,hj,he⟩ | ⟨i,hi,j,hj,he⟩
  · obtain ⟨eq,hv⟩ := h.horizontal i j hi hj
    have heq := hv.distance
    rw [← eq] at heq
    rcases he with rfl | rfl
    · exact (ham_symm _ _).trans_le heq.le
    · exact heq.le
  · obtain ⟨eq,hv⟩ := h.vertical i j hi hj
    have heq := hv.distance
    rw [← eq] at heq
    rcases he with rfl | rfl
    · exact (ham_symm _ _).trans_le heq.le
    · exact heq.le

def fwd (a u : ℕ → Fin n) (i : ℕ) : Step n := ⟨u i, a i, a (i+1)⟩
def bwd (b v : ℕ → Fin n) (j : ℕ) : Step n := ⟨v j, b (j+1), b j⟩

variable {a b u v : ℕ → Fin n}

/-- The arc contributions telescope at all corners, including repeated labels. -/
theorem raw_intervals
    (hA : Exact r c A) (hc : Compatible X Y A) (hs : a 0 = b 0)
    (h : Circuit X Y A p q (fwd a u) (bwd b v)) (w : Corner) (hw : Inside p q w) :
    Raw r c (table A (fwd a u) (bwd b v) w) (a w.1) (b w.2) ∧
      Compatible X Y (table A (fwd a u) (bwd b v) w) := by
  let Z := table A (fwd a u) (bwd b v)
  let ok := fun i j => Raw r c (Z (i,j)) (a i) (b j) ∧ Compatible X Y (Z (i,j))
  have bottom (i : ℕ) (hi : i ≤ p) : ok i 0 := by
    induction i with
    | zero =>
      have h0 : Raw r c A (a 0) (b 0) :=
        ⟨hA.diag,hA.rows,fun j => by rw [hA.cols,hs]⟩
      exact ⟨h0, hc⟩
    | succ i ih =>
      obtain ⟨hz,hc'⟩ := ih (by omega)
      obtain ⟨heq,hv⟩ := h.horizontal i 0 hi (Nat.zero_le q)
      unfold ok Z
      rw [heq]
      exact hv.transfer hz hc' (fun j => by simp only [fwd]; omega)
  obtain ⟨i,j⟩ := w
  obtain ⟨hi,hj⟩ := hw
  change i ≤ p at hi
  change j ≤ q at hj
  change ok i j
  induction j with
  | zero => exact bottom i hi
  | succ j ih =>
    obtain ⟨hz,hc'⟩ := ih (by omega)
    obtain ⟨heq,hv⟩ := h.vertical i j hi hj
    unfold ok Z
    rw [heq]
    exact hv.transfer hz hc' (fun k => by simp only [bwd]; omega)

/-- Repaired, bounded path through a circuit. Neither the grid signs,
the raw imbalance equations, nor any Hamming bounds are assumptions. -/
theorem interval_path (hp : 0 < p) (hq : 0 < q)
    (hX : Exact r c X) (hY : Exact r c Y)
    (hA : Exact r c A) (hc : Compatible X Y A)
    (hs : a 0 = b 0) (ht : a p = b q)
    (ha : ∀ i ≤ p, c (a 0) ≤ c (a i) ∧ c (a i) ≤ c (a p))
    (hb : ∀ j ≤ q, c (b 0) ≤ c (b j) ∧ c (b j) ≤ c (b q))
    (h : Circuit X Y A p q (fwd a u) (bwd b v)) :
    RepairedPath r c X Y p q (table A (fwd a u) (bwd b v)) :=
  repaired_path hp hq hX hY hs ht ha hb (raw_intervals hA hc hs h) h.unit

end Q8.Intervals

namespace Q8.Intervals
open Repair Grid Bridge Classical

variable {n p q : ℕ} {X Y A : Table n} {S T : ℕ → Step n}

def Uses (S : ℕ → Step n) (p : ℕ) (i j : Fin n) := ∃ k < p, (S k).touches i j

private theorem pre_value (A' : Table n) (h : ∀ k < p, Valid X Y A (S k)) (i j : Fin n) :
    pre S A' p i j = if Uses S p i j then !(A i j) else A' i j := by
  induction p with
  | zero => simp [pre,Uses]
  | succ p ih =>
    rw [pre]
    by_cases ht : (S p).touches i j
    · rw [ite_eq_left (show Uses S (p+1) i j from ⟨p,by omega,ht⟩)]
      have hv := h p (by omega)
      rcases ht with ⟨rfl,rfl|rfl⟩
      · simp [Step.run,move,hv.old]
      · simp [Step.run,move,hv.new,hv.ne.symm]
    · have eq : Uses S (p+1) i j ↔ Uses S p i j := by
        constructor
        · rintro ⟨k,hk,hg⟩
          have hne : k ≠ p := by intro he; subst k; exact ht hg
          exact ⟨k,by omega,hg⟩
        · rintro ⟨k,hk,hg⟩
          exact ⟨k,by omega,hg⟩
      rw [untouched _ ht, ih (fun k hk => h k (by omega)), if_congr eq rfl rfl]

/-- Every cell of a prefix rectangle is the original bit toggled exactly on
the selected row steps. In particular at (p,q) this flips the whole circuit. -/
theorem Circuit.toggle (h : Circuit X Y A p q S T) (w : Corner) (hw : Inside p q w)
    (i j : Fin n) : table A S T w i j =
      if Uses S w.1 i j ∨ Uses T w.2 i j then !(A i j) else A i j := by
  unfold table
  rw [pre_value _ (fun k hk => h.backward k (lt_of_lt_of_le hk hw.2)),
      pre_value _ (fun k hk => h.forward k (lt_of_lt_of_le hk hw.1))]
  by_cases hs : Uses S w.1 i j <;> by_cases ht : Uses T w.2 i j <;> simp [hs,ht]

end Q8.Intervals
