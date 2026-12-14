import DirectedKTV.Incidence
import DirectedKTV.Assemble

/-! Components of the uncoloured incidence pairing, and the two ways
to read the row steps of one component from its two extrema. -/
noncomputable section
namespace Q8.Orbit
open Q8.Repair Q8.Incidence Q8.Assemble

variable {n : ℕ} {r c : Margin n}

abbrev Cell (n : ℕ) := Fin n × Fin n

def rm (t : Index r c) (x : Cell n) : Cell n := (x.1,atCell t (.inl x.1) x.2)
def cm (t : Index r c) (x : Cell n) : Cell n := (atCell t (.inr x.2) x.1,x.2)

theorem rm_inv (t : Index r c) : Function.Involutive (rm t) := by
  rintro ⟨i,j⟩
  exact Prod.ext rfl (atCell_inv t (.inl i) j)

theorem cm_inv (t : Index r c) : Function.Involutive (cm t) := by
  rintro ⟨i,j⟩
  exact Prod.ext (atCell_inv t (.inr j) i) rfl

/-- The component of x is the least set containing x closed under both mates. -/
def Reach (t : Index r c) (x y : Cell n) :=
  ∀ S : Cell n → Prop, (∀ z, S z → S (rm t z)) → (∀ z, S z → S (cm t z)) → S x → S y

variable {t : Index r c} {x y z : Cell n}

theorem Reach.refl (t : Index r c) (x : Cell n) : Reach t x x :=
  fun _ _ _ h => h

theorem Reach.row (t : Index r c) (x : Cell n) : Reach t x (rm t x) :=
  fun _ hr _ h => hr x h

theorem Reach.col (t : Index r c) (x : Cell n) : Reach t x (cm t x) :=
  fun _ _ hc h => hc x h

theorem Reach.trans (h : Reach t x y) (g : Reach t y z) : Reach t x z :=
  fun S hr hc h₀ => g S hr hc (h S hr hc h₀)

theorem Reach.symm (h : Reach t x y) : Reach t y x := by
  apply h (fun z => Reach t z x) _ _ (Reach.refl _ _)
  · intro z hz
    exact (Reach.row t (rm t z)).trans (by rw [rm_inv]; exact hz)
  · intro z hz
    exact (Reach.col t (cm t z)).trans (by rw [cm_inv]; exact hz)

structure Linked (t : Index r c) (d : Arc n) : Prop where
  rowS : ∀ i < d.p, rm t (d.u i,d.a i) = (d.u i,d.a (i+1))
  rowT : ∀ j < d.q, rm t (d.v j,d.b (j+1)) = (d.v j,d.b j)
  colS : ∀ i, i+1 < d.p → cm t (d.u i,d.a (i+1)) = (d.u (i+1),d.a (i+1))
  colT : ∀ j, j+1 < d.q → cm t (d.v j,d.b (j+1)) = (d.v (j+1),d.b (j+1))
  start : cm t (d.u 0,d.a 0) = (d.v 0,d.b 0)
  stop : cm t (d.u (d.p-1),d.a d.p) = (d.v (d.q-1),d.b d.q)

end Q8.Orbit
end
