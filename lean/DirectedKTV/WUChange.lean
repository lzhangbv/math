import DirectedKTV.WURepair
import DirectedKTV.UPath

/-! A single grid step as an involution on the symmetric table. -/
noncomputable section
namespace Undir.Rev
open Q8.Repair (Margin Table ham)
open Q8.Sharp (GoodRow)
open Undir.Project
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : Table n} {s x y z : Fin n}

def area (s x z i j : Fin n) :=
  (i = s ∧ (j=x ∨ j=z)) ∨ (j=s ∧ (i=x ∨ i=z))
def flip (s x z : Fin n) (A : Table n) : Table n :=
  fun i j => if area s x z i j then !(A i j) else A i j

theorem flip_swap (s x z : Fin n) (A : Table n) : flip s z x A = flip s x z A := by
  funext i j
  have eq : area s z x i j ↔ area s x z i j := by unfold area; grind
  simp only [flip,eq]

@[simp] theorem inverse (s x z : Fin n) (A : Table n) : flip s x z (flip s x z A) = A := by
  funext i j; unfold flip; split <;> simp

theorem reverse (eq : B = flip s x z A) : A = flip s z x B := by rw [eq,flip_swap s z,inverse]

def oriented (d : Margin n) (h : Bool) (A : Table n) (x y : Fin n) :=
  if h then Raw d A x y else Raw d A y x

def ordered (d : Margin n) (h : Bool) (x y : Fin n) :=
  if h then d y ≤ d x else d x ≤ d y

def value (d : Margin n) (h : Bool) (x y : Fin n) (A : Table n) :=
  if h then map d x y A else map d y x A

variable {h : Bool}

theorem exact_value (a : oriented d h A x y) (o : ordered d h x y) :
    Exact d (value d h x y A) := by
  cases h <;> exact repaired a o

theorem uniq (a : oriented d h A x y) (b : oriented d h B x y) (o : ordered d h x y)
    (eq : value d h x y A = value d h x y B) : A = B := by
  cases h <;> exact inj a b o eq

theorem located {C : State d} (a : oriented d h A x y) (o : ordered d h x y)
    (ev : value d h x y A = C.val) : ∃ i, At A x y i C := by
  by_cases e : x = y
  · subst y
    have ec : A = C.val := by simpa [value] using ev
    exact ⟨x,fun _ => ec.symm,fun i j ne => (ne (by rw [ec])).elim⟩
  cases h
  · have hb := output (x:=y) (y:=x) (d:=d) (A:=A) a o
    change map d y x A = C.val at ev
    rw [ev,Output,ite_eq_right (Ne.symm e)] at hb
    obtain ⟨i,_,hi⟩ := hb
    refine ⟨i,fun u => (e u).elim,?_⟩
    intro u v h1
    rw [hi] at h1
    have h2 := changes u v h1
    grind
  · have hb := output (x:=x) (y:=y) (d:=d) (A:=A) a o
    change map d x y A = C.val at ev
    rw [ev,Output,ite_eq_right e] at hb
    obtain ⟨i,_,hi⟩ := hb
    refine ⟨i,fun u => (e u).elim,?_⟩
    intro u v h1
    rw [hi] at h1
    exact changes u v h1

theorem shift_eq {r : Fin n} (h : Graph A) (g : GoodRow A x y r) (ne : x ≠ y) :
    shift A r x y = flip r x y A := by
  obtain ⟨ry,ax,ay⟩ := g
  have rx : r ≠ x := by rintro rfl; rw [h.diag] at ax; contradiction
  funext i j
  by_cases hi : i = r
  · subst i
    by_cases hx : j = x
    · subst j; simp [shift,flip,area,ax]
    by_cases hy : j = y
    · subst j; simp [shift,flip,area,ay,ne.symm]
    simp [shift,flip,area,hx,hy,rx,ry]
  by_cases hj : j = r
  · subst j
    by_cases hx : i = x
    · subst i; simp [shift,flip,area,hi,h.sym x r,ax]
    by_cases hy : i = y
    · subst i; simp [shift,flip,area,hi,h.sym y r,ay,ne.symm]
    simp [shift,flip,area,hx,hy,rx,ry,hi]
  simp [shift,flip,area,hi,hj]

structure Pivot (A : Table n) (C : State d) (s x y : Fin n) (h : Bool) : Prop where
  loc : At A x y s C
  spec : x ≠ y → C.val = flip s x y A ∧ A s x = h ∧ A s y = !h

theorem pivot {C : State d} (a : oriented d h A x y) (o : ordered d h x y)
    (ev : value d h x y A = C.val) : ∃ i, Pivot A C i x y h := by
  by_cases e : x = y
  · obtain ⟨i,g⟩ := located a o ev
    exact ⟨i,g,fun u => (u e).elim⟩
  cases h
  · have hb := output (x:=y) (y:=x) (d:=d) (A:=A) a o
    change map d y x A = C.val at ev
    rw [ev,Output,ite_eq_right (Ne.symm e)] at hb
    obtain ⟨i,g,hi⟩ := hb
    have k := shift_eq (show Raw d A y x from a).toGraph g (Ne.symm e)
    rw [flip_swap] at k
    refine ⟨i,⟨fun u => (e u).elim,?_⟩,fun _ => ⟨hi.trans k,g.2.2,g.2.1⟩⟩
    intro u v h1
    rw [hi] at h1
    have h2 := changes u v h1
    grind
  · have hb := output (x:=x) (y:=y) (d:=d) (A:=A) a o
    change map d x y A = C.val at ev
    rw [ev,Output,ite_eq_right e] at hb
    obtain ⟨i,g,hi⟩ := hb
    refine ⟨i,⟨fun u => (e u).elim,?_⟩,fun _ =>
      ⟨hi.trans (shift_eq (show Raw d A x y from a).toGraph g e),g.2.1,g.2.2⟩⟩
    intro u v h1
    rw [hi] at h1
    exact changes u v h1

end Undir.Rev
