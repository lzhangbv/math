import DirectedKTV.FTMenu
import DirectedKTV.FCount
import DirectedKTV.FRoute

/-! Decoding a leg at its negative neighbour M.  The two marks are
always stored in forward/backward order in the frame.  The axis bit
selects which of them is traversed between the positive corners. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Partition Assemble Bridge DirectedMix Finset Moves
open Sharp
open scoped Classical
variable {m : ℕ} {r c : Margin m}

structure Key (m : ℕ) where
  vert : Bool
  s : Fin m
  j : Fin m
  x : Fin m
  x' : Fin m
  y : Fin m
  z : Fin m
  deriving DecidableEq

def pack (v : Bool) (j z s x w y : Fin m) : Key m := ⟨v,s,j,x,w,y,z⟩

instance : Fintype (Key m) :=
  Fintype.ofSurjective (fun t : Bool × Fin m × Fin m × Fin m × Fin m × Fin m × Fin m =>
    pack t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2)
    fun a => ⟨(a.vert,a.j,a.z,a.s,a.x,a.x',a.y),rfl⟩

def Key.box (a : Key m) : Box m :=
  if a.vert then (![a.j,a.s,a.j,a.s], ![a.z,a.y,a.x,a.x'])
  else (![a.s,a.j,a.s,a.j], ![a.x,a.x',a.z,a.y])

def display (U V : State r c) := Force.rows U V ∪ Force.cols U V
abbrev Decode (r c : Margin m) := Key m → Bool → State r c → Table m

def short4 (a : Key m) (U V : State r c) :=
  Switch U.val V.val ∧ ∃ l : Fin m, ({a.s,a.x,a.x',a.y} : Finset _) ⊆ insert l (display U V)

def short6 (a : Key m) (U V : State r c) :=
  Triangle U.val V.val ∧ a.s=a.y ∧ ({a.x,a.x',a.y} : Finset _) = display U V

def explains (D : Decode r c) (a : Key m) (U V : State r c) (Z : Table m) :=
  (short4 a U V ∧ (Z=D a true U ∨ Z=D a false V)) ∨
  (short6 a U V ∧ Z=D a true U)

structure ValidNoLoc (a : Data m) (t : Index r c) : Prop where
  small : known a.b a.Z
  raw : Raw r c a.Z (a.b.2 0) (a.b.2 2)
  order : c (a.b.2 0) ≤ c (a.b.2 2)
  comp : a.L = companion t.fst.1.val t.fst.2.val a.Z
  agree : Compatible t.fst.1.val t.fst.2.val a.Z
  opp : ∀ v i, bit (H t.fst) v i = true →
    a.good v (atCell t v i) ≠ a.good v i
  anchor : t.fst.1.val (root a.b).1 (root a.b).2 = a.red
  active : ∃ (d : Arc m), (∀ y : Cell m, d.used y.1 y.2 ↔ Reach t (root a.b) y) ∧
    d.used (root a.b).1 (root a.b).2 ∧
    ∀ x : Cell m, H t.fst x.1 x.2 = true → Coding.Least t x → ¬d.used x.1 x.2 →
      (a.Z x.1 x.2 ≠ t.fst.1.val x.1 x.2 ↔ (Mask.cellId m x).val < key d)

def tag (D : Decode r c) (t : Index r c) (U V : State r c) (a : Key m) :=
  Weighted.Pins t a.box ∧ ∃ d : Data m, ValidNoLoc d t ∧ d.b = a.box ∧ explains D a U V d.Z

def lip (n : ℕ) (D : Decode r c) (t : Index r c) (g : Table m → ℝ) :=
  ∀ (U V : State r c) a, tag D t U V a →
    |g U.val - g V.val| ≤ (if Switch U.val V.val then 1 else (n:ℝ)) * (Weighted.mult t a.box)⁻¹
end Q8.Rev
