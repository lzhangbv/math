import DirectedKTV.Mixing

/-! One-coordinate toggles of a Boolean cube. -/
namespace Q8.Cube
variable {k : ℕ}
def toggle (i : Fin k) (x : Fin k → Bool) : Fin k → Bool :=
  fun j => if j = i then !(x j) else x j

theorem toggle_self (i : Fin k) (x : Fin k → Bool) : toggle i x i = !(x i) := by
  simp [toggle]

theorem toggle_ne (i : Fin k) (x : Fin k → Bool) : toggle i x ≠ x := by
  intro h
  have H := congrFun h i
  simp [toggle] at H

theorem toggle_injective (x : Fin k → Bool) : Function.Injective (fun i => toggle i x) := by
  intro i j h
  by_contra hne
  have H := congrFun h i
  simp [toggle,hne] at H
end Q8.Cube
