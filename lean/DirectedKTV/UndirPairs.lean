import DirectedKTV.UndirBase
import DirectedKTV.Orbit
import DirectedKTV.Partition

/-!
# Paired double cover
Each red-blue bijection on the incidences of one undirected vertex is
copied to both roles in the directed cover. The number of independent
choices is the single product of local factorials.
-/
noncomputable section
namespace Undir.Cover
open Q8.Repair Q8.Incidence Q8.Orbit DirectedMix.Pairing Finset
open scoped Classical

variable {n : ℕ} {d : Margin n}
abbrev Ends (d : Margin n) := State d × State d

def orient (X : State d) : Q8.Kernel.State d d :=
  ⟨X.val, X.property.diag, fun i => by
    refine Eq.trans ?_ (X.property.cols i)
    exact sum_congr rfl (fun j _ => congrArg Bool.toNat (X.property.sym i j)), X.property.cols⟩

def liftEnds (z : Ends d) : Endpts d d := (orient z.1,orient z.2)

abbrev Stars (z : Ends d) (v : Fin n) := D (H (liftEnds z)) (.inl v)
abbrev Palette (z : Ends d) (v : Fin n) := colour (liftEnds z) (.inl v)
abbrev Pairs (z : Ends d) := Systems (Stars z) (Palette z)

theorem pairing_count (z : Ends d) : Fintype.card (Pairs z) = F (Stars z) :=
  systems_card _ _ (fun i => somePsi (liftEnds z) (.inl i))

private abbrev ByBits (f g : Fin n → Bool) :=
  Pair (fun j : {i // f i = true} => g j)

private def transport {f g f' g' : Fin n → Bool} (hf : f = f') (hg : g = g') :
    ByBits f g → ByBits f' g' := by
  subst f' g'
  exact id

private theorem transfer {f g f' g' : Fin n → Bool} (hf : f = f') (hg : g = g')
    (p : ByBits f g) (j : Fin n) (h : f j = true) (h' : f' j = true) :
    (mate p ⟨j,h⟩).val = (mate (transport hf hg p) ⟨j,h'⟩).val := by
  subst f' g'
  rfl

variable {z : Ends d}

theorem graph_bit (X : State d) (i : Fin n) :
    bit (orient X).val (.inl i) = bit (orient X).val (.inr i) :=
  funext (fun j => X.property.sym i j)

theorem diff_bit (z : Ends d) (i : Fin n) :
    bit (H (liftEnds z)) (.inl i) = bit (H (liftEnds z)) (.inr i) := by
  funext j
  change xor (z.1.val i j) (z.2.val i j) = xor (z.1.val j i) (z.2.val j i)
  rw [z.1.property.sym i j,z.2.property.sym i j]

def liftPairs (p : Pairs z) : Psi (liftEnds z)
  | .inl i => p i
  | .inr i => transport (diff_bit z i) (graph_bit z.1 i) (p i)

def idx (p : Pairs z) : Index d d := ⟨liftEnds z,liftPairs p⟩

theorem coherent (p : Pairs z) (i j : Fin n) :
    atCell (idx p) (.inl i) j = atCell (idx p) (.inr i) j := by
  by_cases h : bit (H (liftEnds z)) (.inl i) j = true
  · have h' : bit (H (liftEnds z)) (.inr i) j = true := by rw [← diff_bit]; exact h
    rw [atCell_eq (idx p) (.inl i) ⟨j,h⟩,atCell_eq (idx p) (.inr i) ⟨j,h'⟩]
    exact transfer (diff_bit z i) (graph_bit z.1 i) (p i) j h h'
  have h' : bit (H (liftEnds z)) (.inr i) j ≠ true := by rw [← diff_bit]; exact h
  unfold atCell
  split
  · exact (h (by assumption)).elim
  · split
    · exact (h' (by assumption)).elim
    · rfl

theorem swap_row (p : Pairs z) (x : Cell n) :
    (rm (idx p) x).swap = cm (idx p) x.swap :=
  Prod.ext (coherent p x.1 x.2) rfl

theorem swap_col (p : Pairs z) (x : Cell n) :
    (cm (idx p) x).swap = rm (idx p) x.swap :=
  Prod.ext rfl (coherent p x.2 x.1).symm

theorem swap_reach {p : Pairs z} {x y : Cell n} (h : Reach (idx p) x y) :
    Reach (idx p) x.swap y.swap := by
  apply h (fun u => Reach (idx p) x.swap u.swap) _ _ (Reach.refl _ _)
  · intro u hu
    rw [swap_row]
    exact hu.trans (Reach.col _ _)
  intro u hu
  rw [swap_col]
  exact hu.trans (Reach.row _ _)

end Undir.Cover
