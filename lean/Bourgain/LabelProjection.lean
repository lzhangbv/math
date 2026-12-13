import Bourgain.HighTail
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open OAI.NumberTheory.Transcendence.Fields
variable {D : Type} [Fintype D]
variable {g : Generic u} {s : Finset I} {z : I → FieldAt u QI}


def freeLabel (w : Obs R) := (w.P,w.free)

theorem freeLabel_map (u : Ultrafilter (Obs R)) :
    Tendsto (freeLabel (R := R)) (u : Filter _) (↑(u.map freeLabel) : Filter _) := le_rfl

def line (f : Fin r → Pool R → QI) (w : Obs R) :=
  (∑ i, f i w.P * w.tail i) / (∑ i, w.tail i)

theorem line_proj (w : Obs R) (d : Direction r) (f : Fin r → Pool R → QI)
    (hf : ∀ i, d.c i = alg (f i w.P)) : w.proj d = alg (line f w) := by
  let b := coord (w.z R.first)
  have he : line f w = (∑ i, f i w.P * coord (w.z i)) / -coord (w.x+w.y) := by
    change (∑ i, f i w.P * (coord (w.z i) / b)) / (∑ i, coord (w.z i) / b) = _
    simp only [← mul_div_assoc,← sum_div,tail_sum_coord]
    exact div_div_div_cancel_right₀ (coord_ne w.P.hn (w.hz R.first)) _ _
  simp only [he,Obs.proj,hf,map_div₀,map_sum,map_neg,map_mul]

theorem line_escapes (g : Generic u) (f : Fin r → Pool R → QI)
    (hf : ∃ i j, cls u (f i ∘ Obs.P) ≠ cls u (f j ∘ Obs.P)) :
    Escapes u freeLabel (line f) := by
  obtain ⟨i,j,hij⟩ := hf
  let sep (P : Pool R) := ∃ i j, alg (f i P) ≠ alg (f j P)
  let d (P : Pool R) : Direction r :=
    if h : sep P then ⟨fun i => alg (f i P),h⟩ else R.axis
  intro b
  filter_upwards [mk_ne_mk.mp hij,g d (fun P t => alg (b (P, invFun alg t)))] with w hw he
  have h : sep w.P := ⟨i,j,alg.injective.ne hw⟩
  intro hh
  apply he
  rw [line_proj w (d w.P) f (fun i => by simp only [d,dite_eq_left h]),hh,
    leftInverse_invFun alg.injective w.free]
  rfl

theorem line_cls (u : Ultrafilter (Obs R)) (f : Fin r → Pool R → QI) :
    cls u (line f) =
      (∑ i, cls u (f i ∘ Obs.P) * tailElt u i) / (∑ i, tailElt u i) := by
  let t (i : Fin r) (w : Obs R) := w.tail i
  have he : line f = (fun w : Obs R => ∑ i, f i w.P * t i w) / (∑ i, t i) := by
    funext w
    rw [Pi.div_apply,Finset.sum_apply]
    rfl
  rw [he,cls,mk_div,map_sum,show mk (u := u) (F := fun _ => QI)
      (fun w : Obs R => ∑ i, f i w.P * t i w) = _ from cls_sum u univ f t]
  rfl

/-- Any separating family in the moving field gives a transcendental projection. -/
theorem transcendental_line (g : Generic u) (c : Fin r → FieldAt u QI)
    (hc : ∀ i, c i ∈ moving g) (hs : ∃ i j, c i ≠ c j) :
    letI := (pull QI (freeLabel_map u)).toAlgebra
    Transcendental (FieldAt (u.map freeLabel) QI)
      ((∑ i, c i * tailElt u i) / (∑ i, tailElt u i)) := by
  choose f hf using fun i => ((mem_moving g).mp (hc i)).1
  have he : ∃ i j, cls u (f i ∘ Obs.P) ≠ cls u (f j ∘ Obs.P) := by
    simpa only [hf] using hs
  have ht := (line_escapes g f he).transcendental (freeLabel_map u)
  simp only [line_cls,hf] at ht
  exact ht

end Bourgain.Adelic
