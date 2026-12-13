import Bourgain.Radical
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.QuotientGroup.Basic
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


def kernel (g : Generic u) : Subgroup (FieldAt u QI)ˣ where
  carrier := {x | Same g x.val 1}
  one_mem' := Same.of_moving (by simp)
  mul_mem' := by
    rintro x y ⟨l,hl,hn,he⟩ ⟨m,hm,hn',he'⟩
    refine ⟨l*m,mul_mem hl hm,mul_ne_zero hn hn',?_⟩
    simp only [div_one,Units.val_mul] at he he' ⊢
    rw [mul_mul_mul_comm]
    exact mul_mem he he'
  inv_mem' := by
    rintro x ⟨l,hl,hn,he⟩
    refine ⟨l⁻¹,inv_mem hl,inv_ne_zero hn,?_⟩
    simp only [div_one,Units.val_inv_eq_inv_val] at he ⊢
    rw [← mul_inv]
    exact inv_mem he

abbrev Classes (g : Generic u) := Additive ((FieldAt u QI)ˣ ⧸ kernel g)

def tag (g : Generic u) (x : (FieldAt u QI)ˣ) : DivisibleHull (Classes g) :=
  DivisibleHull.mk (Additive.ofMul (QuotientGroup.mk x)) 1

theorem tag_null (ha : Regular g a) (h : tag g (Units.mk0 a ha.ne) = 0) : Same g a 1 := by
  let x := Units.mk0 a ha.ne
  obtain ⟨n,hn⟩ := DivisibleHull.mk_eq_mk.mp
    (show tag g x = DivisibleHull.mk (0 : Classes g) 1 from h.trans (DivisibleHull.mk_zero _).symm)
  change n.val • (1 : ℕ) • Additive.ofMul (QuotientGroup.mk x : _ ⧸ kernel g) =
    n.val • (1 : ℕ) • (0 : Classes g) at hn
  rw [one_nsmul,one_nsmul] at hn
  have he : (QuotientGroup.mk (x ^ n.val) : _ ⧸ kernel g) = 1 := by
    rw [QuotientGroup.mk_pow]
    apply Additive.ofMul.injective
    rw [ofMul_pow,hn]
    exact nsmul_zero (M := Classes g) n.val

  have hh : x ^ n.val ∈ kernel g := (QuotientGroup.eq_one_iff _).mp he
  apply same_of_pow n.property ha
  change Same g (↑(x ^ n.val)) 1 at hh
  rw [Units.val_pow_eq_pow_val] at hh
  exact hh

structure Weight (g : Generic u) where
  val : FieldAt u QI → ℚ
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → val (a*b) = val a + val b
  equal : ∀ a b, a ≠ 0 → b ≠ 0 → Same g a b → val a = val b

theorem Weight.one (w : Weight g) : w.val 1 = 0 := by
  have h := w.mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  linarith

theorem Weight.div (w : Weight g) (ha : a ≠ 0) (hb : b ≠ 0) :
    w.val (a/b) = w.val a - w.val b := by
  rw [eq_sub_iff_add_eq,← w.mul _ _ (div_ne_zero ha hb) hb,div_mul_cancel₀ _ hb]

theorem Weight.neg (w : Weight g) (ha : a ≠ 0) : w.val (-a) = w.val a :=
  w.equal _ _ (neg_ne_zero.mpr ha) ha (Same.of_moving (by rw [neg_div,div_self ha];simp))

theorem hull_separate {M : Type} [AddCommGroup M] (v : DivisibleHull M) (hv : v ≠ 0) :
    ∃ L : DivisibleHull M →+ ℚ, L v = 1 := by
  let _ : Module ℚ (DivisibleHull M) := DivisibleHull.instModuleRat
  have h : LinearIndependent ℚ (fun _ : Unit => v) := linearIndependent_unique_iff.mpr hv
  obtain ⟨L,hL⟩ := li_iff_dual.mp h (fun _ => 1)
  exact ⟨L.toAddMonoidHom,hL ()⟩

theorem exists_weight (ha : Regular g a) (hn : ¬ Same g a 1) :
    ∃ w : Weight g, w.val a = 1 := by
  obtain ⟨L,hL⟩ := hull_separate (M := Classes g) (tag g (Units.mk0 a ha.ne))
    (fun h => hn (tag_null ha h))
  let f (x : FieldAt u QI) : ℚ := if h : x ≠ 0 then L (tag g (Units.mk0 x h)) else 0
  have hf {x} (hx : x ≠ 0) : f x = L (tag g (Units.mk0 x hx)) := dite_eq_left hx
  refine ⟨⟨f,?_,?_⟩,(hf ha.ne).trans hL⟩
  · intro x y hx hy
    rw [hf (mul_ne_zero hx hy),hf hx,hf hy,← map_add]
    apply congrArg L
    unfold tag
    rw [DivisibleHull.mk_add_mk_left,show Units.mk0 (x*y) (mul_ne_zero hx hy) =
      Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl,QuotientGroup.mk_mul]
    rfl
  · intro x y hx hy he
    have hm : Units.mk0 x hx / Units.mk0 y hy ∈ kernel g := by
      change Same g (↑(Units.mk0 x hx / Units.mk0 y hy)) 1
      simpa [Same] using he
    have he' := (QuotientGroup.eq_one_iff _).mpr hm
    rw [QuotientGroup.mk_div,div_eq_one] at he'
    rw [hf hx,hf hy,tag,tag,he']

end Bourgain.Adelic
