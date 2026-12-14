import DirectedKTV.Near
import DirectedKTV.LocalShort
import DirectedKTV.Partition
import DirectedKTV.Prefix
import DirectedKTV.Cancel

noncomputable section
namespace Q8.Sharp
open Repair Kernel LocalShort Incidence Orbit Partition Assemble Intervals Bridge Grid
open scoped Classical
variable {n : ℕ} {r c : Margin n} {d : Arc n} {X Y Z : Table n}
abbrev Slots (n : ℕ) := Fin 4 → Fin n
abbrev Box (n : ℕ) := Slots n × Slots n

def Has (s : Slots n) (i : Fin n) : Prop := ∃ k, s k = i
def localTo (b : Box n) := Within (Has b.1) (Has b.2)
def pos (i j : ℕ) (w : Corner) := (w.1 = i ∨ w.1 = i+1) ∧ (w.2 = j ∨ w.2 = j+1)
def other (i k : ℕ) := if k = i then i+1 else i
def frame (d : Arc n) (i j : ℕ) (w : Corner) (l m : Fin n) : Box n :=
  (![d.u i,d.v j,l,m],![d.a w.1,d.a (other i w.1),d.b w.2,d.b (other j w.2)])

def known (b : Box n) (Z : Table n) : Prop :=
  Z (b.1 0) (b.2 0) = true ∧ Z (b.1 0) (b.2 1) = false ∧ Z (b.1 1) (b.2 2) = false

def stain (b : Box n) (Z : Table n) (x y : Fin n) :=
  if x = b.1 0 ∧ (y = b.2 0 ∨ y = b.2 1) then false
  else if x = b.1 1 ∧ (y = b.2 2 ∨ y = b.2 3) then true else Z x y

def tint (b : Box n) (Z : Table n) : V n → Fin n → Bool
  | .inl i, j => Z i j
  | .inr j, i => stain b Z i j

def root (b : Box n) : Cell n := (b.1 0,b.2 0)

structure Place (d : Arc n) (i j : ℕ) (w : Corner) : Prop where
  hi : i < d.p
  hj : j < d.q
  xy : pos i j w

variable {i j : ℕ} {w : Corner} {l m : Fin n}
theorem Place.inside (h : Place d i j w) : Inside d.p d.q w := by
  obtain ⟨hi,hj,hx,hy⟩ := h
  constructor <;> omega

theorem Place.first (h : Place d i j w) (x y : Fin n) :
    (x = d.u i ∧ (y = d.a w.1 ∨ y = d.a (other i w.1))) ↔ (d.S i).touches x y := by
  obtain ⟨_,_,hx,_⟩ := h
  rcases hx with a|a <;> simp [other,a,Step.touches,Arc.S,fwd,or_comm]
theorem Place.second (h : Place d i j w) (x y : Fin n) :
    (x = d.v j ∧ (y = d.b w.2 ∨ y = d.b (other j w.2))) ↔ (d.T j).touches x y := by
  obtain ⟨_,_,_,hy⟩ := h
  rcases hy with a|a <;> simp [other,a,Step.touches,Arc.T,bwd,or_comm]

theorem Place.stain_eq (h : Place d i j w) (l m : Fin n) (Z : Table n) (x y : Fin n) :
    stain (frame d i j w l m) Z x y = if (d.S i).touches x y then false
      else if (d.T j).touches x y then true else Z x y := by
  simp only [stain, ← h.first, ← h.second]
  rfl

theorem Place.used (h : Place d i j w) (l m : Fin n) :
    d.used (root (frame d i j w l m)).1 (root (frame d i j w l m)).2 :=
  Or.inl ⟨i,h.hi,(h.first _ _).mp ⟨rfl,Or.inl rfl⟩⟩

variable {D L F : List (Arc n)}
theorem Place.entries (h : Place d i j w) (l m : Fin n)
    (p : Plan X Y c D) (eq : D = L ++ d :: F) :
    known (frame d i j w l m) (d.grid (state X L) w) := by
  have st := (p.valid d (by simp [eq])).steps
  have f := st.forward i h.hi
  have b := st.backward j h.hj
  have sf : X (d.u i) (d.a i) = true := f.old
  have df : X (d.u i) (d.a (i+1)) = false := f.new
  have sb : X (d.v j) (d.b (j+1)) = true := b.old
  have db : X (d.v j) (d.b j) = false := b.new
  change d.grid _ _ (d.u i) (d.a w.1) = true ∧
    d.grid _ _ (d.u i) (d.a (other i w.1)) = false ∧ d.grid _ _ (d.v j) (d.b w.2) = false
  rw [p.bitS eq h.inside h.hi ((h.first _ _).mp ⟨rfl,.inl rfl⟩),
      p.bitS eq h.inside h.hi ((h.first _ _).mp ⟨rfl,.inr rfl⟩),
      p.bitT eq h.inside h.hj ((h.second _ _).mp ⟨rfl,.inl rfl⟩)]
  rcases h.xy.1 with a|a <;> rcases h.xy.2 with b|b <;> simp [a,b,other,sf,df,sb,db]
end Q8.Sharp
