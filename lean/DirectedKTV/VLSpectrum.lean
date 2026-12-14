import DirectedKTV.Polynomial

/-! The spectral interpretation, for finite symmetric lazy chains.
The second eigenvalue is attained on the sphere orthogonal to constants.
We prove the eigenvector equation from the quadratic maximization. -/
noncomputable section
namespace Q8.Rev
open DirectedMix Finset
open scoped Classical Real
variable {S : Type} [Fintype S]

def meanSphere (S : Type) [Fintype S] : Set (S → ℝ) :=
  {f | ∑ i, f i = 0 ∧ norm2 f = 1}

def second (K : Chain S) := sSup (quad K '' meanSphere S)
def gap (K : Chain S) := 1 - second K

def Eigen (K : Chain S) (l : ℝ) (f : S → ℝ) :=
  0 < norm2 f ∧ ∀ x, step K f x = l * f x

def SecondSpec (K : Chain S) (l : ℝ) :=
  (∃ f : S → ℝ, ∑ i, f i = 0 ∧ Eigen K l f) ∧
    ∀ a : ℝ, ∀ g : S → ℝ, Eigen K a g → (∑ i, g i = 0) → a ≤ l

theorem sq_below (f : S → ℝ) (x : S) : (f x)^2 ≤ norm2 f :=
  single_le_sum (f:=fun i => (f i)^2) (fun _ _ => sq_nonneg _) (mem_univ _)

private theorem scale_norm (a : ℝ) (g : S → ℝ) :
    norm2 (fun x => a * g x) = a^2 * norm2 g := by
  simp only [norm2,mul_pow,mul_sum]

private theorem unit (g : S → ℝ) (hg : ∑ x, g x = 0) (hp : 0 < norm2 g) :
    (fun x => (√(norm2 g))⁻¹ * g x) ∈ meanSphere S := by
  refine ⟨?_,?_⟩
  · simp only [←mul_sum,hg,mul_zero]
  rw [scale_norm,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

private theorem inhabited (hn : 1 < Fintype.card S) : (meanSphere S).Nonempty := by
  obtain ⟨x,y,hxy⟩ := Fintype.one_lt_card_iff.mp hn
  let g := fun z => (if z=x then (1:ℝ) else 0) - (if z=y then 1 else 0)
  have h : 0 < norm2 g := lt_of_lt_of_le (by simp [g,hxy]) (sq_below g x)
  exact ⟨_,unit g (by simp [g,sum_sub_distrib]) h⟩

private theorem compact_unit (S : Type) [Fintype S] : IsCompact (meanSphere S) := by
  have h1 : IsClosed {f : S → ℝ | ∑ i, f i = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h2 : IsClosed {f : S → ℝ | norm2 f = 1} :=
    isClosed_eq (by unfold norm2; fun_prop) continuous_const
  apply (isCompact_Icc (a:=fun _ : S => (-1:ℝ)) (b:=fun _ => 1)).of_isClosed_subset (h1.inter h2)
  intro f hf
  have e : norm2 f = 1 := hf.2
  constructor <;> intro x <;> dsimp <;> nlinarith [sq_below f x]

theorem attained (K : Chain S) (hn : 1 < Fintype.card S) :
    ∃ f ∈ meanSphere S, quad K f = second K ∧
      ∀ g : S → ℝ, (∑ x, g x = 0) → quad K g ≤ second K * norm2 g := by
  have hq : Continuous (quad K) := by unfold quad step; fun_prop
  obtain ⟨f,hf,max⟩ := (compact_unit S).exists_isMaxOn (inhabited hn) hq.continuousOn
  have greatest : IsGreatest (quad K '' meanSphere S) (quad K f) := by
    refine ⟨⟨f,hf,rfl⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact max hg
  have h : second K = quad K f := greatest.csSup_eq
  refine ⟨f,hf,h.symm,?_⟩
  intro g hg
  by_cases hp : 0 < norm2 g
  · let a := (√(norm2 g))⁻¹
    have e : quad K (fun x => a*g x) = a^2 * quad K g := by
      simpa only [zero_mul,mul_zero,add_zero,zero_pow (by decide : 2 ≠ (0:ℕ))]
        using quad_expand K g g a 0
    have u := max (unit g hg hp)
    change quad K (fun x => a * g x) ≤ quad K f at u
    rw [e,←h] at u
    unfold a at u
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_le_iff₀ hp,mul_comm] at u
    exact u
  have z : g = fun _ => 0 := by
    funext x
    nlinarith [sq_below g x]
  simp [z,quad,norm2]


theorem eigen_quad {K : Chain S} {a : ℝ} {f : S → ℝ} (e : Eigen K a f) :
    quad K f = a * norm2 f := by
  unfold quad norm2
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e.2]
  ring

theorem mean_zero_of_ne {K : Chain S} {a : ℝ} {f : S → ℝ} (e : Eigen K a f)
    (ha : a ≠ 1) : ∑ x, f x = 0 := by
  have g := step_sum K f
  simp_rw [e.2,←mul_sum] at g
  apply (mul_eq_zero.mp (show (a-1)*(∑ x, f x) = 0 by rw [sub_mul,g,one_mul,sub_self])).resolve_left
  exact sub_ne_zero.mpr ha

theorem eigen_range {K : Chain S} {a : ℝ} {f : S → ℝ} (e : Eigen K a f) :
    0 ≤ a ∧ a ≤ 1 := by
  have h := quad_nn K f
  have v : 0 ≤ energy K f := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (K.nn _ _) (sq_nonneg _)
  rw [energy_id,eigen_quad e] at v
  rw [eigen_quad e] at h
  exact ⟨nonneg_of_mul_nonneg_left h e.1,le_of_mul_le_mul_right (by linarith) e.1⟩

theorem second_spec (K : Chain S) (hn : 1 < Fintype.card S) :
    SecondSpec K (second K) := by
  obtain ⟨f,⟨eq,sz⟩,hq,mx⟩ := attained K hn
  refine ⟨⟨f,eq,by rw [sz]; norm_num,?_⟩,?_⟩
  · let g := fun x => step K f x - second K * f x
    have hg : (∑ x, g x) = 0 := by simp only [g,sum_sub_distrib,step_sum,eq,←mul_sum,mul_zero,sub_zero]
    have pos : 0 ≤ norm2 g := sum_nonneg fun _ _ => sq_nonneg _
    have orth : ∑ x, g x * f x = 0 := by
      calc
        _ = quad K f - second K * norm2 f := by
          unfold quad norm2
          rw [mul_sum,←sum_sub_distrib]
          apply sum_congr rfl
          intro x _
          unfold g
          ring
        _ = 0 := by rw [hq,sz,mul_one,sub_self]
    have inner : ∑ x, g x * step K f x = norm2 g := by
      calc
        _ = norm2 g + second K * (∑ x, g x * f x) := by
          unfold norm2
          rw [mul_sum,←sum_add_distrib]
          apply sum_congr rfl
          intro x _
          unfold g
          ring
        _ = norm2 g := by rw [orth,mul_zero,add_zero]
    have size : norm2 (fun i => 1*f i + 1*g i) = 1 + norm2 g := by
      calc
        _ = norm2 f + 2*(∑ x, g x * f x) + norm2 g := by
          unfold norm2
          rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
          apply sum_congr rfl
          intro x _
          ring
        _ = 1 + norm2 g := by rw [sz,orth,mul_zero,add_zero]
    have high := mx (fun i => 1*f i + 1*g i) (by simp only [one_mul,sum_add_distrib,eq,hg,add_zero])
    rw [quad_expand,inner,hq,size] at high
    have h1 : second K ≤ 1 := by
      have v : 0 ≤ energy K f := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (K.nn _ _) (sq_nonneg _)
      rw [energy_id,hq,sz] at v; linarith
    have hz : norm2 g = 0 := by nlinarith [quad_nn K g,mul_le_mul_of_nonneg_right h1 pos]
    intro x
    have hw : g x = 0 := by nlinarith [sq_below g x]
    exact sub_eq_zero.mp hw
  · intro a g e h
    apply le_of_mul_le_mul_right _ e.1
    rw [←eigen_quad e]
    exact mx g h

theorem gap_bound {C : ℝ} {K : Chain S} (hC : 0 < C) (hp : PI K C)
    (hn : 1 < Fintype.card S) : 1 / C ≤ gap K := by
  obtain ⟨f,⟨h0,hf⟩,hq,_⟩ := attained K hn
  have h := hp f h0
  rw [energy_id,hq,hf] at h
  rw [gap,div_le_iff₀ hC]
  linarith
end Q8.Rev
