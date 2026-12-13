import Bourgain.Projection
import Bourgain.HeightSupport
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {B : Type} [Fintype B]

def Small (u : Ultrafilter (Obs R)) (x : Obs R → QI) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : Obs R in u, height (x w) ≤ ε * w.P.H

def Paid (u : Ultrafilter (Obs R)) (x : Obs R → QI) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w : Obs R in u, ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p) ∧ primeWeight S ≤ ε * w.P.H ∧ UnitOff (S ∪ w.primes) (x w)

theorem Paid.of_unit {x : Obs R → QI} (hu : ∀ w, UnitOff w.primes (x w)) :
    Paid u x := by
  intro ε hε
  refine Eventually.of_forall fun w => ⟨∅,by simp,?_,by simpa using hu w⟩
  simpa [primeWeight] using mul_nonneg hε.le (zero_le_one.trans w.P.hH)

theorem Small.paid {x : Obs R → QI} (hh : Small u x) (hx : cls u x ≠ 0) : Paid u x := by
  let C : ℝ := 2 * Module.finrank ℚ QI
  have hc : 0 < C := mul_pos (by norm_num) (Nat.cast_pos.mpr Module.finrank_pos)
  intro ε hε
  filter_upwards [hh _ (div_pos hε hc),mk_ne_zero.mp hx] with w hw hn
  obtain ⟨S,hS,hs,hu⟩ := height_support hn
  refine ⟨S,hS,hs.trans ?_,hu.mono subset_union_left⟩
  exact (mul_le_mul_of_nonneg_left hw hc.le).trans_eq (by
    rw [← mul_assoc,mul_div_cancel₀ _ hc.ne'])

theorem Paid.family {f : B → Obs R → QI} (hp : ∀ j, Paid u (f j))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w : Obs R in u, ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧
      primeWeight S ≤ ε * w.P.H ∧ ∀ j, UnitOff (S ∪ w.primes) (f j w) := by
  let d := ε / (Fintype.card B + 1 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_all.mpr (fun j => hp j d hd)] with w hw
  choose T ht hh hu using hw
  refine ⟨univ.biUnion T,?_,?_,fun j => (hu j).mono
    (union_subset_union (subset_biUnion_of_mem T (mem_univ j)) (Subset.refl _))⟩
  · intro p h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact ht j _ hj
  · refine (weight_union univ T).trans ((sum_le_card_nsmul _ _ _ (fun j _ => hh j)).trans ?_)
    rw [card_univ,nsmul_eq_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans w.P.hH)
    have e : ((Fintype.card B : ℝ)+1)*d = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith

theorem bounded_support (b : B → Pool R → QI)
    (hn : ∀ j, cls (u.map Obs.P) (b j) ≠ 0)
    (hb : ∀ j, ∃ C : ℝ, ∀ᶠ P : Pool R in u.map Obs.P, height (b j P) ≤ C * P.H) :
    ∃ C : ℝ, ∀ᶠ P : Pool R in u.map Obs.P, ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p) ∧ primeWeight S ≤ C * P.H ∧ ∀ j, UnitOff S (b j P) := by
  choose c hc using hb
  refine ⟨2 * Module.finrank ℚ QI * (∑ j, c j),?_⟩
  filter_upwards [eventually_all.mpr hc,eventually_all.mpr fun j => mk_ne_zero.mp (hn j)]
    with P h h'
  obtain ⟨S,hS,hs,hu⟩ := family_support (fun j => b j P) h'
  refine ⟨S,hS,hs.trans ?_,hu⟩
  rw [mul_assoc _ (∑ j, c j) P.H,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (by positivity)

end Bourgain.Adelic
