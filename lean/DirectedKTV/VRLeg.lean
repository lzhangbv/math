import DirectedKTV.VRShort
import DirectedKTV.VRJump
import DirectedKTV.VMass
import DirectedKTV.VGrid

/-! Reconstruct the opposite raw corner from either end of a positive leg.
Only the diagonal obstruction can incur the additional triangular charge. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Assemble Partition Finset Intervals Bridge Moves Sharp
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {t : Index r c} {g : Table m → ℝ}
  {a : Key m} {X Y : State r c} {M : Table m} {y z : Fin m}

def decoder : Decode r c := fun k first U =>
  let col := if first then k.x else k.x'
  let Z := if k.vert then undo U.val k.y col else undo U.val col k.y
  flipRow k.j k.y k.z (if first then Z else flipRow k.s k.x k.x' Z)

theorem charge (hg : lip n decoder t g) (h : Joined a X Y)
    (hx : M=decoder a true X) (hy : M=decoder a false Y)
    (mk : ∀ U V, explains decoder a U V M → tag decoder t U V a)
    (ey : a.y=y ∨ a.y=z) :
    |g X.val-g Y.val| ≤ toll n t a.s a.j y z := by
  have eq : (Weighted.mult t a.box)⁻¹ = Weighted.cost t a.s * Weighted.cost t a.j := by
    cases e:a.vert <;> simp [Weighted.mult,Weighted.cost,Key.box,e,mul_comm]
  have nn : 0 ≤ Weighted.cost t a.s * Weighted.cost t a.j := by
    unfold Weighted.cost; positivity
  unfold toll
  rcases h with ht|⟨E,h₁,h₂⟩
  · have he : a.s=y ∨ a.s=z := by rw [ht.2.1]; exact ey
    refine (hg X Y a (mk _ _ (.inr ⟨ht,hx⟩))).trans ?_
    rw [eq,ite_eq_left he]
    apply mul_le_mul_of_nonneg_right _ nn
    split <;> linarith
  have step (U V : State r c) (h : U=V ∨ short4 a U V)
      (hd : M=decoder a true U ∨ M=decoder a false V) :
      |g U.val-g V.val| ≤ Weighted.cost t a.s * Weighted.cost t a.j := by
    rcases h with rfl|sw
    · simpa using nn
    simpa only [ite_eq_left sw.1,one_mul,eq] using hg U V a (mk _ _ (.inl ⟨sw,hd⟩))
  refine (abs_sub_le _ (g E.val) _).trans ((add_le_add (step X E h₁ (.inl hx))
    (step E Y h₂ (.inr hy))).trans ?_)
  rw [← two_mul]
  apply mul_le_mul_of_nonneg_right _ nn
  split <;> linarith
end Q8.Rev
