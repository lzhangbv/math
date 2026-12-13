import Bourgain.Separation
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


theorem closest_power (n : ℕ) (b : QI) :
    ∃ y : QI, y ≠ 0 ∧ ∀ x : QI, x ≠ 0 → height (y^n/b) ≤ height (x^n/b) := by
  let S := {v : QI | ∃ y : QI, y ≠ 0 ∧ v = y^n/b}
  let : Northcott (height (K := QI)) := ⟨finite_height⟩
  obtain ⟨v,⟨y,hy,rfl⟩,hv⟩ := Northcott.exists_min_image height S
    ⟨1^n/b,1,one_ne_zero,rfl⟩
  exact ⟨y,hy,fun x hx => hv _ ⟨x,hx,rfl⟩⟩

theorem low_pow {n : ℕ} (hn : 0 < n) (h : a^n ∈ low g) : a ∈ low g := by
  obtain ⟨x,rfl⟩ := mk_surjective a
  rw [← map_pow] at h
  have he := (cls_low g (x ^ n)).mp h
  apply (cls_low g _).mpr
  intro ε hε
  filter_upwards [he _ hε] with w hw
  rw [Pi.pow_apply,height_pow] at hw
  exact (le_mul_of_one_le_left (height_nonneg _) (by exact_mod_cast hn : (1:ℝ) ≤ n)).trans hw

theorem nearest_low {n : ℕ} {b : Pool R → QI} {x : Obs R → QI}
    (hn : cls u x ≠ 0) (h : (cls u x)^n / cls u (b ∘ Obs.P) ∈ low g) :
    ∃ y : Pool R → QI, cls u (y ∘ Obs.P) ≠ 0 ∧
      cls u (y ∘ Obs.P)^n / cls u (b ∘ Obs.P) ∈ low g := by
  choose y hy hmin using fun P => closest_power n (b P)
  refine ⟨y,mk_ne_zero.mpr (Eventually.of_forall fun _ => hy _),?_⟩
  unfold cls at h hn ⊢
  rw [← map_pow,← mk_div] at h ⊢
  apply (cls_low g _).mpr
  intro ε hε
  filter_upwards [(cls_low g _).mp h ε hε,mk_ne_zero.mp hn] with w hw hx
  exact (hmin w.P (x w) hx).trans hw

/-- The height-zero quotient is saturated even over the fixed Gaussian
field. A nearest power is chosen separately in each pool. -/
theorem same_of_pow {n : ℕ} (hn : 0 < n) (ha : Regular g a)
    (h : Same g (a^n) 1) : Same g a 1 := by
  obtain ⟨l,hl,hln,hm⟩ := h
  rw [div_one] at hm
  obtain ⟨⟨b,hb⟩,_⟩ := (mem_moving g).mp hm
  have h₁ : a^n / cls u (b ∘ Obs.P) ∈ low g := by
    rw [hb,div_mul_eq_div_div,div_self (pow_ne_zero _ ha.ne),one_div]
    exact (low g).inv_mem hl
  obtain ⟨y,hy,hh⟩ := nearest_low (x := a.rep) (n := n) (b := b)
    (g := g) (by rw [cls,mk_rep];exact ha.ne) (by rw [cls,mk_rep];exact h₁)
  let v := cls u (y ∘ Obs.P)
  have hv : v/a ∈ low g := by
    apply low_pow hn
    have hn' : cls u (b ∘ Obs.P) ≠ 0 := hb.trans_ne (mul_ne_zero (pow_ne_zero _ ha.ne) hln)
    rw [div_pow,← div_div_div_cancel_right₀ hn']
    exact (low g).div_mem hh h₁
  refine ⟨v/a,hv,div_ne_zero hy ha.ne,?_⟩
  rw [div_one,mul_div_cancel₀ _ ha.ne]
  refine (mem_moving g).mpr ⟨⟨y,rfl⟩,?_⟩
  exact (mul_div_cancel₀ v ha.ne) ▸ (bddHeight g.scale).mul_mem ha.bounded (low_growth g hv)

end Bourgain.Adelic
