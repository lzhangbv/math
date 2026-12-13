import Bourgain.Fibers

noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Retained
open Pattern
variable {r n : ℕ} {B T : Type} [Fintype B] [Fintype T]
  {a : Circle n → ℝ} {R : Regime r} (S : Retained R a B T)

set_option maxHeartbeats 1200000 in
theorem realize {θ V Ksel Kmass ℓ : ℝ} (hV : 1 ≤ V) (hℓ : 0 ≤ ℓ)
    (hs : (rate (r+2) + 1)*charge S.t S.P + 2*ℓ ≤
      sigma θ (univ \ high (r+2)).card * (∑ i, S.P.labelEntropy (S.t i)) + Ksel)
    (hm : ((r+2 : ℕ) : ℝ)*Real.log V - ℓ - Kmass ≤ Real.log S.Z) :
    ∃ A : Selection R θ V Ksel Kmass, A.HasRows n := by
  have hp : Paired S.tag := read_paired S.t S.paired
  let A : Selection R θ V Ksel Kmass := {
    Ω := S.Group
    X := Coord (r+2)
    Y := Finset B
    L := Finset B
    C := Finset (Fin (r+2) × B)
    T := T
    P := S.measure
    d := data S.tag
    hd := read_inj S.t S.paired
    row := row
    high := high (r+2)
    twice := twice _
    triple := triple _
    shared := shared _
    edge := by convert edge r using 1;ext; simp only [mem_sdiff]
    t := S.tag
    ν := fun _ => S.mass
    hn := fun _ => S.mass_nn
    hv := S.mass_pos
    hs := fun _ => S.mass_sum
    Z := S.Z
    cost := charge S.t S.P
    ℓ := ℓ
    c := rate (r+2)
    hZ := S.hZ
    hB := hV
    hcost := charge_nn _ _
    hℓ := hℓ
    code := code S.tag
    tax := fun _ l => rate (r+2) * (l.card : ℝ)
    coarse := coarse S.tag hp
    refineRow := refine_row S.tag
    hcard := card_code S.tag
    htotal := tax_total S.t S.P
    hsel := by unfold measure tag; rw [entropy_total]; convert hs using 1;congr 5; ext; simp only [mem_sdiff]
    hmass := hm
    u := S.cell
    w := S.normalized
    hw := S.norm_nn
    positive := S.positive
    normalize := S.normalize
    slice := S.pieceAt
    admissible := by
      intro e he w v hv
      exact S.piece_ok e (by simpa only [mem_sdiff] using he) w v
        (by convert hv using 1;congr 2;exact Subsingleton.elim _ _) }
  refine ⟨A,?_⟩
  intro e he w J hJ _
  exact S.model e (by simpa only [A,mem_sdiff] using he) w J (by convert hJ using 1;congr 3;exact Subsingleton.elim _ _)

end Bourgain.Retained
