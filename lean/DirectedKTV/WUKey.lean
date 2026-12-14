import DirectedKTV.WUShort
import DirectedKTV.UWCountPairs

/-! A projected leg key. The companion and the original orientation
bit are counted separately. Order of components after the two flags is
the second mark j, its far end z, and the four labels s,x,x',y. -/
noncomputable section
namespace Undir.Rev
open Q8.Kernel Q8.Sharp Finset
open Q8.Repair (Margin Table)
open Q8.Weighted (mult Pins)
open scoped Classical
variable {n : ℕ} {d : Margin n} {A B : Table n} {X Y : State d}

abbrev Key (n : ℕ) := Bool × Bool × Fin n × Fin n × (Fin 4 → Fin n)
abbrev Code (n : ℕ) := Bool × Bool × Fin n × Fin n × Fin n × (Fin 4 → Option (Fin 4))

def key (h late : Bool) (j z s x xp y : Fin n) : Key n :=
  (h,late,j,z,![s,x,xp,y])

namespace Key
def axis (k : Key n) := k.1
def late (k : Key n) := k.2.1
def j (k : Key n) := k.2.2.1
def z (k : Key n) := k.2.2.2.1
def s (k : Key n) := k.2.2.2.2 0
def x (k : Key n) := k.2.2.2.2 1
def xp (k : Key n) := k.2.2.2.2 2
def y (k : Key n) := k.2.2.2.2 3

def box (k : Key n) : Box n :=
  if k.axis then (![k.s,k.j,k.s,k.s],![k.x,k.xp,k.z,k.y])
  else (![k.j,k.s,k.s,k.s],![k.z,k.y,k.x,k.xp])

def current (k : Key n) := if k.late then k.xp else k.x
def edge (k : Key n) (X Y : State d) := if k.late then Y else X
def restore (k : Key n) (A : Table n) :=
  flip k.j k.y k.z (if k.late then flip k.s k.x k.xp A else A)

def accepts (k : Key n) (X Y : State d) (R : Table n) :=
  ∃ A : Table n, oriented d k.axis A k.current k.y ∧
    ordered d k.axis k.current k.y ∧
    value d k.axis k.current k.y A = (k.edge X Y).val ∧ R = k.restore A

theorem unique {k : Key n} (a : k.accepts X Y A) (b : k.accepts X Y B) : A = B := by
  obtain ⟨u,hu,o,ex,rfl⟩ := a
  obtain ⟨v,hv,_,ey,rfl⟩ := b
  rw [uniq hu hv o (ex.trans ey.symm)]
end Key
variable {s x y z : Fin n}

def decode (p : Quad n) (c : Code n) : Key n :=
  (c.1,c.2.1,c.2.2.1,c.2.2.2.1,
    fun i => (c.2.2.2.2.2 i).elim c.2.2.2.2.1 (fun j => p j))

def menu (X Y : State d) : Finset (Key n) :=
  if h : Switch X Y then univ.image (decode h.choose) else ∅

theorem menu_size (X Y : State d) : (menu X Y).card ≤ 2500*n^3 := by
  unfold menu; split
  · apply card_image_le.trans
    simp only [card_univ,Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
      Fintype.card_bool,Fintype.card_fin]
    exact le_of_eq (by ring)
  simp

theorem visible {h l : Bool} {j w : Fin n} (e : Exposed s x z y X Y) :
    key h l j w s x z y ∈ menu X Y := by
  obtain ⟨F,cs,hs,hx,hz,hy,sw,g⟩ := e
  let p := sw.choose
  obtain ⟨⟨ha,_,hb,_⟩,eq⟩ := sw.choose_spec
  have h02 := g (p 0) (p 2) (by rw [←eq];simp [p,toggle,Across,ha])
  have h13 := g (p 1) (p 3) (by rw [←eq];simp [p,toggle,Across,hb])
  let U := univ.image p
  have sub : U ⊆ F := by
    apply image_subset_iff.mpr
    intro i _
    fin_cases i
    · exact h02.1
    · exact h13.1
    · exact h02.2
    · exact h13.2
  have card : U.card = 4 := by rw [show U = univ.image p from rfl,card_image_of_injective _ p.injective,card_univ,Fintype.card_fin]
  have one : (F \ U).card ≤ 1 := by rw [card_sdiff_of_subset sub,card];omega
  let _ : Nonempty (Fin n) := ⟨x⟩
  obtain ⟨u,hu⟩ := card_le_one_iff_subset_singleton.mp one
  let a := ![s,x,z,y]
  have mem (i : Fin 4) : a i ∈ F := by
    fin_cases i
    · exact hs
    · exact hx
    · exact hz
    · exact hy
  have hit (i : Fin 4) : ∃ v : Option (Fin 4), v.elim u (fun j => p j) = a i := by
    by_cases hi : a i ∈ U
    · obtain ⟨b,_,he⟩ := mem_image.mp hi
      exact ⟨some b,he⟩
    exact ⟨none,(mem_singleton.mp (hu (mem_sdiff.mpr ⟨mem i,hi⟩))).symm⟩
  choose f hf using hit
  rw [menu,dite_eq_left sw]
  refine mem_image.mpr ⟨(h,l,j,w,u,f),mem_univ _,?_⟩
  exact congrArg (fun g => (h,l,j,w,g)) (funext hf)

def tag (X Y : State d) (k : Key n) (t : Lift.Index d) :=
  ∃ R L red, k.accepts X Y R ∧ Record.Valid t k.box R L red ∧ Pins (Lift.full t) k.box ∧
    Raw d L (k.box.2 2) (k.box.2 0) ∧ d (k.box.2 0) ≤ d (k.box.2 2)

end Undir.Rev
