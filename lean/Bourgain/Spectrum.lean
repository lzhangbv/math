import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The spectral characterization on the standard two-torus.
This module depends only on Mathlib. The eigenfunction condition is stated
in terms of continuous derivatives along the two coordinate circles. -/
open MeasureTheory UnitAddTorus Finset Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Independent

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
abbrev T := UnitAddTorus (Fin 2)
abbrev Z := Fin 2 → ℤ
abbrev V := Fin 2 → ℝ

theorem character (v : Z) (t : V) :
    mFourier v (fun j => (t j : UnitAddCircle)) =
      Complex.exp (2 * (π : ℂ) * Complex.I * ((v 0 : ℂ) * t 0 + (v 1 : ℂ) * t 1)) := by
  change (∏ j, fourier (v j) (t j : UnitAddCircle)) = _
  rw [Fin.prod_univ_two, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  push_cast
  rw [div_one, div_one]
  congr 1
  ring

theorem mean_integral {ι : Type} [Fintype ι] (v : ι → Z) (a : ι → ℂ) (p : ℝ) :
    (∫ t : T, ‖∑ i, a i * mFourier (v i) t‖ ^ p) =
    ∫ t : Fin 2 → ℝ in {t | ∀ j, t j ∈ Set.Ioc (0:ℝ) 1},
      ‖∑ i, a i * Complex.exp (2 * (π : ℂ) * Complex.I *
        ((v i 0 : ℂ) * t 0 + (v i 1 : ℂ) * t 1))‖ ^ p := by
  rw [UnitAddTorus.integral_preimage _ (fun _ => 0)]
  simp only [zero_add,character]

theorem moment_integrable {ι : Type} [Fintype ι] (v : ι → Z) (a : ι → ℂ)
    {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun t : T => ‖∑ i, a i * mFourier (v i) t‖ ^ p) volume := by
  have h : Continuous (fun t : T => ∑ i, a i * mFourier (v i) t) := by fun_prop
  exact (h.norm.rpow_const fun _ => Or.inr (zero_le_one.trans hp)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def Lattice (n : ℕ) := { v : Fin 2 → ℤ // v 0 ^ 2 + v 1 ^ 2 = (n : ℤ) }

instance (n : ℕ) : Fintype (Lattice n) := by
  let box := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have bound (v : Lattice n) (j : Fin 2) : v.val j ∈ box := by
    have h : v.val j ^ 2 ≤ (n : ℤ) := by
      have e := v.property
      fin_cases j <;> simp <;> nlinarith [sq_nonneg (v.val 0), sq_nonneg (v.val 1)]
    change _ ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [show 0 ≤ (n : ℤ) by positivity]
  let g : Lattice n → Fin 2 → ↥box := fun v j => ⟨v.val j, bound v j⟩
  exact Fintype.ofInjective g (fun v w h => Subtype.ext
    (funext fun j => congrArg Subtype.val (congrFun h j)))

def SquareEstimate : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ a : Lattice n → ℂ,
    (∫ t : Fin 2 → ℝ in {t | ∀ j, t j ∈ Set.Ioc (0:ℝ) 1},
      ‖∑ i : Lattice n, a i * Complex.exp (2 * (π : ℂ) * Complex.I *
        ((i.val 0 : ℂ) * t 0 + (i.val 1 : ℂ) * t 1))‖ ^ p) ^ p⁻¹ ≤
          C * Real.sqrt (∑ i, ‖a i‖ ^ 2)

def TorusEstimate : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n →
    ∀ v : ι → Fin 2 → ℤ, Function.Injective v →
    (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = (n : ℤ)) → ∀ a : ι → ℂ,
      (∫ t : UnitAddTorus (Fin 2), ‖∑ i, a i * mFourier (v i) t‖ ^ p) ^ p⁻¹ ≤
        C * Real.sqrt (∑ i, ‖a i‖ ^ 2)

theorem to_square (h : TorusEstimate) : SquareEstimate := by
  intro p hp
  obtain ⟨C, hC, H⟩ := h p hp
  refine ⟨C,hC,fun n hn a => ?_⟩
  have e := H (Lattice n) n hn (fun i => i.val) (fun _ _ h => Subtype.ext h)
    (fun i => i.property) a
  rw [mean_integral] at e
  exact e

def shift (j : Fin 2) (t : ℝ) : T :=
  fun l => (((if l = j then t else 0) : ℝ) : UnitAddCircle)

@[simp] theorem shift_zero (j : Fin 2) : shift j 0 = 0 := by
  ext l
  simp [shift]

theorem char_add (k : Z) (x y : T) :
    mFourier k (x+y) = mFourier k x * mFourier k y := by
  simp only [mFourier,ContinuousMap.coe_mk,Pi.add_apply,fourier_apply,smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

def rate (k : Z) (j : Fin 2) : ℂ := 2 * (π : ℂ) * Complex.I * k j

theorem shift_deriv (k : Z) (j : Fin 2) :
    HasDerivAt (fun t => mFourier k (shift j t)) (rate k j) (0:ℝ) := by
  have he : (fun t => mFourier k (shift j t)) =
      fun t : ℝ => Complex.exp (rate k j * t) := by
    funext t
    unfold shift
    rw [character k (fun l : Fin 2 => if l=j then t else 0)]
    fin_cases j <;> simp [rate, mul_assoc]
  rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (rate k j)).cexp)

theorem translate (f : C(T,ℂ)) (k : Z) (y : T) :
    (∫ x : T, mFourier (-k) x * f (x + y)) =
      mFourier k y * mFourierCoeff f k := by
  have h : mFourier k y * mFourier (-k) y = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero]; rfl
  simp only [mFourierCoeff,smul_eq_mul]
  rw [← integral_add_right_eq_self (fun x : T => mFourier (-k) x * f x) y,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [char_add,← mul_assoc,mul_left_comm (mFourier k y) _ _,h,mul_one]

def Partial (j : Fin 2) (f g : C(T,ℂ)) : Prop :=
  ∀ (x : T) (t : ℝ), HasDerivAt (fun s : ℝ => f (x + shift j s)) (g (x + shift j t)) t

theorem derivative_coeff {j : Fin 2} {f g : C(T,ℂ)} (hf : Partial j f g) (k : Z) :
    mFourierCoeff g k = rate k j * mFourierCoeff f k := by
  let H (a : C(T,ℂ)) (t : ℝ) (x : T) := mFourier (-k) x * a (x + shift j t)
  have hc (a) (t) : Continuous (H a t) := by unfold H; fun_prop
  have hb : ∀ᵐ x : T ∂volume, ∀ t ∈ (Set.univ : Set ℝ), ‖H g t x‖ ≤ ‖g‖ :=
    Eventually.of_forall fun x t _ => by
      unfold H
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right ((mFourier (-k)).norm_coe_le_norm x)
        (norm_nonneg _)).trans (by rw [mFourier_norm,one_mul];exact g.norm_coe_le_norm _)
  have hd : ∀ᵐ x : T ∂volume, ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun s => H f s x) (H g t x) t :=
    Eventually.of_forall fun x t _ => (hf x t).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure T))
    (x₀ := (0:ℝ)) (s := Set.univ) (F := H f) (F' := H g) (bound := fun _ => ‖g‖)
    univ_mem (Eventually.of_forall fun t => (hc f t).aestronglyMeasurable)
    ((hc f 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc g 0).aestronglyMeasurable hb (integrable_const _) hd).2
  have he : (fun t => ∫ x, H f t x) =
      fun t => mFourier k (shift j t) * mFourierCoeff f k :=
    funext fun t => translate f k _
  rw [he] at h
  have r := h.unique ((shift_deriv k j).mul_const (mFourierCoeff f k))
  simpa only [H,shift_zero,add_zero,mFourierCoeff,smul_eq_mul] using r

/-- Classical Laplace equation with continuous first and pure second partials.
The real parameter along each circle has period one. -/
def Eigen (f : C(T,ℂ)) (E : ℝ) : Prop :=
  ∃ fx fy fxx fyy : C(T,ℂ),
    Partial 0 f fx ∧ Partial 1 f fy ∧ Partial 0 fx fxx ∧ Partial 1 fy fyy ∧
    ∀ x : T, -(fxx x + fyy x) = (E : ℂ) * f x

def freqSq (k : Z) : ℤ := k 0 ^ 2 + k 1 ^ 2

theorem coeff_energy {f : C(T,ℂ)} {E : ℝ} (h : Eigen f E)
    (k : Z) (hne : mFourierCoeff f k ≠ 0) :
    (E : ℂ) = 4 * (π : ℂ)^2 * freqSq k := by
  obtain ⟨fx,fy,fxx,fyy,hx,hy,hxx,hyy,he⟩ := h
  have hi (g : C(T,ℂ)) : Integrable (fun x : T => mFourier (-k) x * g x) volume := by
    have hc : Continuous (fun x : T => mFourier (-k) x * g x) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : (E : ℂ) * mFourierCoeff f k =
      -(mFourierCoeff fxx k + mFourierCoeff fyy k) := by
    simp only [mFourierCoeff,smul_eq_mul]
    rw [← integral_const_mul, ← integral_add (hi fxx) (hi fyy), ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc,mul_comm (E : ℂ),mul_assoc,← he,mul_neg,mul_add]
  rw [derivative_coeff hxx, derivative_coeff hyy, derivative_coeff hx, derivative_coeff hy] at hh
  apply mul_right_cancel₀ hne
  rw [hh]
  unfold rate freqSq
  push_cast
  linear_combination (-4 * (π : ℂ)^2 * ((k 0 : ℂ)^2 + (k 1 : ℂ)^2) * mFourierCoeff f k) *
    Complex.I_sq

theorem spectral_circle {f : C(T,ℂ)} {E : ℝ} (h : Eigen f E) :
    ∃ n : ℕ, ∀ k : Z, mFourierCoeff f k ≠ 0 → freqSq k = (n : ℤ) := by
  by_cases hn : ∃ k : Z, mFourierCoeff f k ≠ 0
  · obtain ⟨k,hk⟩ := hn
    have hpos : 0 ≤ freqSq k := by unfold freqSq; positivity
    refine ⟨(freqSq k).toNat,fun l hl => ?_⟩
    rw [Int.toNat_of_nonneg hpos]
    have he := (coeff_energy h l hl).symm.trans (coeff_energy h k hk)
    have hn : (4 : ℂ) * (π : ℂ)^2 ≠ 0 := by
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact_mod_cast mul_left_cancel₀ hn he
  · exact ⟨1,fun k hk => (hn ⟨k,hk⟩).elim⟩

theorem fourier_expansion {f : C(T,ℂ)} {n : ℕ}
    (hn : ∀ k : Z, mFourierCoeff f k ≠ 0 → freqSq k = (n : ℤ)) :
    ∃ a : Lattice n → ℂ, (f : T → ℂ) = fun t => ∑ i, a i * mFourier i.val t := by
  let S : Finset Z := univ.image (fun i : Lattice n => i.val)
  have h0 : ∀ k ∉ S, mFourierCoeff f k = 0 := by
    intro k hk
    by_contra hne
    exact hk (mem_image.mpr ⟨⟨k,hn k hne⟩,mem_univ _,rfl⟩)
  have hs : Summable (mFourierCoeff f) := summable_of_ne_finset_zero h0
  refine ⟨fun i => mFourierCoeff f i.val,?_⟩
  funext t
  let g (k : Z) := mFourierCoeff f k • mFourier k t
  have hz : ∀ k ∉ S, g k = 0 := fun k hk => by simp [g,h0 k hk]
  have he : f t = ∑ k ∈ S, g k := (hasSum_mFourier_series_apply_of_summable hs t).unique
    (hasSum_sum_of_ne_finset_zero hz)
  unfold S at he
  apply he.trans
  have hi : Set.InjOn (fun i : Lattice n => i.val) (↑(univ : Finset (Lattice n))) :=
    fun _ _ _ _ e => Subtype.ext e
  exact Finset.sum_image (f := g) hi

theorem zero_circle {f : C(T,ℂ)}
    (hn : ∀ k : Z, mFourierCoeff f k ≠ 0 → freqSq k = ((0 : ℕ) : ℤ)) :
    ∃ c : ℂ, (f : T → ℂ) = fun _ => c := by
  obtain ⟨a,he⟩ := fourier_expansion hn
  have hz (i : Lattice 0) : i.val = (0 : Z) := by
    have h := i.property
    change i.val 0 ^ 2 + i.val 1 ^ 2 = (0:ℤ) at h
    have h0 : i.val 0 = 0 := by nlinarith [sq_nonneg (i.val 1)]
    have h1 : i.val 1 = 0 := by nlinarith [sq_nonneg (i.val 0)]
    funext j
    fin_cases j <;> simp [h0,h1]
  refine ⟨∑ i, a i,?_⟩
  rw [he]
  funext t
  exact sum_congr rfl fun i _ => by rw [hz,mFourier_zero]; simp

def NormEstimate : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (n : ℕ), 1 ≤ n →
    ∀ v : ι → Fin 2 → ℤ, Function.Injective v →
    (∀ i, v i 0 ^ 2 + v i 1 ^ 2 = (n : ℤ)) → ∀ a : ι → ℂ,
      lpNorm (fun t : T => ∑ i, a i * mFourier (v i) t) (ENNReal.ofReal p) volume ≤
        C * lpNorm (fun t : T => ∑ i, a i * mFourier (v i) t) 2 volume

def EigenEstimate : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∀ (E : ℝ) (f : C(UnitAddTorus (Fin 2),ℂ)),
    Eigen f E → lpNorm f (ENNReal.ofReal p) volume ≤ C * lpNorm f 2 volume

theorem to_eigen (h : NormEstimate) : EigenEstimate := by
  intro p hp
  obtain ⟨C,hC,H⟩ := h p hp
  refine ⟨max 1 C,lt_of_lt_of_le hC (le_max_right ..),fun E f hf => ?_⟩
  obtain ⟨n,hn⟩ := spectral_circle hf
  rcases Nat.eq_zero_or_pos n with rfl|hpos
  · obtain ⟨c,hc⟩ := zero_circle hn
    have he : (volume : Measure T) ≠ 0 := MeasureTheory.IsProbabilityMeasure.ne_zero _
    rw [hc, lpNorm_const (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' he,
      lpNorm_const (by norm_num) he]
    simp only [probReal_univ, Real.one_rpow, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left ..)
  · obtain ⟨a,ha⟩ := fourier_expansion hn
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 C) (lpNorm_nonneg ..))
    rw [ha]
    exact H (Lattice n) n hpos (fun i => i.val) (fun i j h => Subtype.ext h)
      (fun i => i.property) a

def wave {n : ℕ} (a : Lattice n → ℂ) : C(T,ℂ) :=
  ⟨fun x => ∑ i, a i * mFourier i.val x,by fun_prop⟩

def stepCoeff {n : ℕ} (j : Fin 2) (a : Lattice n → ℂ) (i : Lattice n) :=
  a i * rate i.val j

theorem diff_wave {n : ℕ} (j : Fin 2) (a : Lattice n → ℂ) :
    Partial j (wave a) (wave (stepCoeff j a)) := by
  intro x t
  refine HasDerivAt.fun_sum (u := univ)
    (A := fun i s => a i * mFourier i.val (x + shift j s))
    (A' := fun i => stepCoeff j a i * mFourier i.val (x + shift j t)) ?_
  intro i _
  have he (s : ℝ) : mFourier i.val (x + shift j s) =
      mFourier i.val x * Complex.exp (rate i.val j * s) := by
    rw [char_add]
    unfold shift
    rw [character i.val (fun l : Fin 2 => if l=j then s else 0)]
    fin_cases j <;> simp [rate,mul_assoc]
  simp only [he]
  have hd := (((hasDerivAt_id' t).ofReal_comp.const_mul (rate i.val j)).cexp.const_mul
    (mFourier i.val x)).const_mul (a i)
  simp only [Complex.ofReal_one,mul_one] at hd
  unfold stepCoeff
  convert hd using 1
  ring

theorem wave_equation {n : ℕ} (a : Lattice n → ℂ) :
    Eigen (wave a) (4 * π^2 * (n : ℝ)) := by
  refine ⟨_,_,_,_,diff_wave 0 a,diff_wave 1 a,
    diff_wave 0 (stepCoeff 0 a),diff_wave 1 (stepCoeff 1 a),fun x => ?_⟩
  simp only [wave, ContinuousMap.coe_mk, ← sum_add_distrib,← sum_neg_distrib,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : (n : ℂ) = (i.val 0 : ℂ)^2 + (i.val 1 : ℂ)^2 := by
    have hh := congrArg (fun b : ℤ => (b : ℂ)) i.property.symm
    simpa only [Int.cast_natCast,Int.cast_add,Int.cast_pow] using hh
  unfold stepCoeff rate
  push_cast
  rw [h]
  linear_combination (-4 * (π : ℂ)^2 * ((i.val 0 : ℂ)^2 + (i.val 1 : ℂ)^2) *
    a i * mFourier i.val x) * Complex.I_sq

/-- Equivalence of the differential and finite Fourier descriptions at
each eigenvalue, including zero. -/
theorem spectrum_iff (n : ℕ) (f : C(T,ℂ)) :
    Eigen f (4 * π^2 * (n : ℝ)) ↔ ∃ a : Lattice n → ℂ, f = wave a := by
  constructor
  · intro hf
    have hn (k : Z) (hk : mFourierCoeff f k ≠ 0) : freqSq k = (n : ℤ) := by
      have he := (coeff_energy hf k hk).symm
      push_cast at he
      have hc : (4 : ℂ) * (π : ℂ)^2 ≠ 0 := mul_ne_zero (by norm_num)
        (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      exact_mod_cast mul_left_cancel₀ hc he
    obtain ⟨a,ha⟩ := fourier_expansion hn
    exact ⟨a, ContinuousMap.ext fun t => congrFun ha t⟩
  · rintro ⟨a,rfl⟩
    exact wave_equation a

end Independent
