import DirectedKTV.Mixing

/- Routing and traffic bounds. A certificate has concrete path and injective
   serial data. It does not take a spectral gap, TV bound or load as input. -/
noncomputable section
namespace DirectedMix
open Finset
variable {S R : Type} [Fintype S] [DecidableEq S] [Fintype R]

abbrev Code (S : Type) (M : ℕ) := S × (Fin 17 → Fin (M+1))

def edges (p : ℕ → S) (l : ℕ) : Finset (S × S) :=
  (range l).image (fun i => (p i, p (i+1)))

structure Routes (K : Chain S) (M : ℕ) (R : Type) [Fintype R] where
  p : R → ℕ → S
  len : R → ℕ
  bound : ∀ r, len r ≤ 3*M^2
  simple : ∀ r, Set.InjOn (fun i => (p r i,p r (i+1))) ↑(range (len r))
  cap : ∀ r e, e ∈ edges (p r) (len r) → 1 ≤ 2*(M:ℝ)^2 * K.P e.1 e.2
  den : R → ℕ
  pos : ∀ r, 0 < den r
  mass : ∀ (z : S × S) r, (p r 0,p r (len r)) = z →
    (univ.filter (fun a : R => (p a 0,p a (len a)) = z)).card = den r
  full : ∀ z : S × S, ∃ r, (p r 0,p r (len r)) = z
  code : S × S → R → Code S M
  serial : S × S → R → ℕ
  limit : ∀ e r, e ∈ edges (p r) (len r) → serial e r < den r
  fixedDen : ∀ e r s, e ∈ edges (p r) (len r) → e ∈ edges (p s) (len s) →
    code e r = code e s → den r = den s
  decode : ∀ e r s, e ∈ edges (p r) (len r) → e ∈ edges (p s) (len s) →
    code e r = code e s → serial e r = serial e s → r = s

namespace Routes
variable {K : Chain S} {M : ℕ} (A : Routes K M R)
def wt (r : R) : ℝ := 1 / (A.den r : ℝ)
def demand (r : R) := (A.p r 0, A.p r (A.len r))
def useEdge (r : R) := edges (A.p r) (A.len r)
def load (e : S × S) := ∑ r with e ∈ A.useEdge r, A.wt r

theorem weight_nn (r : R) : 0 ≤ A.wt r := by unfold wt; positivity

theorem demand_sum (f : S → ℝ) :
    ∑ r, A.wt r * diff f (A.demand r).1 (A.demand r).2 =
    ∑ x, ∑ y, diff f x y := by
  rw [← sum_fiberwise univ A.demand]
  trans ∑ z : S × S, diff f z.1 z.2
  · apply sum_congr rfl
    intro z _
    obtain ⟨s,hs⟩ := A.full z
    let T := univ.filter fun r => A.demand r = z
    have hs' : T.card = A.den s := A.mass z s hs
    calc
      _ = ∑ _r ∈ T, (1 / (A.den s:ℝ)) * diff f z.1 z.2 := by
        apply sum_congr rfl
        intro r hr
        have h : A.demand r = z := (mem_filter.mp hr).2
        have hd : A.den r = A.den s := (A.mass z r h).symm.trans hs'
        simp only [h,wt,hd]
      _ = _ := by
        have hp : (A.den s : ℝ) ≠ 0 := by exact_mod_cast (A.pos s).ne'
        rw [sum_const,hs',nsmul_eq_mul];field_simp
  · exact Fintype.sum_prod_type _

theorem traffic (e : S × S) :
    A.load e ≤ (Fintype.card S:ℝ) * ((M:ℝ)+1)^17 := by
  unfold load
  rw [← sum_fiberwise _ (A.code e)]
  have h (z : Code S M) :
      (∑ r ∈ (univ.filter fun r => e ∈ A.useEdge r) with A.code e r = z, A.wt r) ≤ 1 := by
    let T := (univ.filter fun r => e ∈ A.useEdge r).filter fun r => A.code e r = z
    change (∑ r ∈ T, A.wt r) ≤ 1
    by_cases ht : T.Nonempty
    · obtain ⟨s,hs⟩ := ht
      have info (r) (hr : r ∈ T) : e ∈ A.useEdge r ∧ A.code e r = z := by
        simpa [T] using hr
      have eq (r) (hr : r ∈ T) : A.den r = A.den s :=
        A.fixedDen e r s (info r hr).1 (info s hs).1
          ((info r hr).2.trans (info s hs).2.symm)
      have hc : T.card ≤ (range (A.den s)).card := by
        apply card_le_card_of_injOn (A.serial e)
        · intro r hr
          rw [mem_coe,mem_range,← eq r hr]
          exact A.limit e r (info r hr).1
        · intro r hr a ha he
          exact A.decode e r a (info r hr).1 (info a ha).1
            ((info r hr).2.trans (info a ha).2.symm) he
      rw [card_range] at hc
      have hp : (0:ℝ) < A.den s := by exact_mod_cast A.pos s
      calc
        _ = ∑ _r ∈ T, 1 / (A.den s:ℝ) :=
          sum_congr rfl fun r hr => by rw [wt,eq r hr]
        _ ≤ 1 := by
          rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ hp,one_mul]
          exact_mod_cast hc
    · rw [not_nonempty_iff_eq_empty.mp ht, sum_empty];norm_num
  apply le_trans (sum_le_sum (s:=univ) fun z _ => h z)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Code,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  push_cast
  exact le_of_eq (by ring)

theorem route_cost (r : R) (f : S → ℝ) :
    diff f (A.demand r).1 (A.demand r).2 ≤
      3*(M:ℝ)^2 * ∑ e ∈ A.useEdge r, diff f e.1 e.2 := by
  unfold useEdge edges
  rw [sum_image (A.simple r)]
  have hh := sum_mul_sq_le_sq_mul_sq (range (A.len r))
    (fun _ => (1:ℝ)) (fun i => f (A.p r i) - f (A.p r (i+1)))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  rw [sum_range_sub' (fun i => f (A.p r i))] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast A.bound r)
    (sum_nonneg fun i _ => sq_nonneg _))

theorem load_energy (f : S → ℝ) :
    ∑ e : S × S, A.load e * diff f e.1 e.2 ≤
    ((Fintype.card S : ℝ) * ((M:ℝ)+1)^17) * (2*(M:ℝ)^2) * energy K f := by
  let B := (Fintype.card S : ℝ) * ((M:ℝ)+1)^17
  have hl (e : S × S) : A.load e ≤ B * (2*(M:ℝ)^2) * K.P e.1 e.2 := by
    have bn : 0 ≤ B := by unfold B; positivity
    by_cases h : ∃ r, e ∈ A.useEdge r
    · obtain ⟨r,hr⟩ := h
      rw [mul_assoc]
      exact (A.traffic e).trans (le_mul_of_one_le_right bn (A.cap r e hr))
    · push Not at h
      have hz : A.load e = 0 := by simp [load,h]
      rw [hz]; exact mul_nonneg (by positivity) (K.nn _ _)
  rw [Fintype.sum_prod_type]
  unfold energy
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
    rw [← mul_assoc _ (K.P _ _) _]
    exact mul_le_mul_of_nonneg_right (hl (x,y)) (sq_nonneg _)

theorem accounting (f : S → ℝ) :
    ∑ r, A.wt r * (∑ e ∈ A.useEdge r, diff f e.1 e.2) =
      ∑ e : S × S, A.load e * diff f e.1 e.2 := by
  unfold load
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm (γ := S × S)]
  apply sum_congr rfl
  intro r _
  rw [← sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,mul_sum]

def C (M : ℕ) : ℝ := 6 * (M:ℝ)^4 * ((M:ℝ)+1)^17

include A in
theorem poincare : PI K (C M) := by
  intro f hf
  by_cases h : Nonempty S
  · have hn : (0:ℝ) < Fintype.card S := by positivity
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = ∑ r, A.wt r * diff f (A.demand r).1 (A.demand r).2 := by
        rw [A.demand_sum, sum_diff f hf];ring
      _ ≤ ∑ r, A.wt r * (3*(M:ℝ)^2 * ∑ e ∈ A.useEdge r, diff f e.1 e.2) :=
          sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (A.route_cost r f) (A.weight_nn r)
      _ = 3*(M:ℝ)^2 * ∑ e : S × S, A.load e * diff f e.1 e.2 := by
          rw [← A.accounting, mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
          apply (mul_le_mul_of_nonneg_left (A.load_energy f) (show 0 ≤ 3*(M:ℝ)^2 by positivity)).trans
          exact le_of_eq (by unfold C; ring)
  · have := not_nonempty_iff.mp h
    simp [norm2,energy]

include A in
theorem tv_bound (hm : 1 ≤ M) {ε : ℝ} (he : 0 < ε) (z : S) (t : ℕ)
    (ht : C M * (Real.log (Fintype.card S) / 2 + Real.log (1/ε)) ≤ (t:ℝ)) :
    tv K z t ≤ ε := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hb : (1:ℝ) < C M := by
    have h4 : (1:ℝ) ≤ (M:ℝ)^4 := one_le_pow₀ h
    have h17 : (1:ℝ) ≤ ((M:ℝ)+1)^17 := one_le_pow₀ (by linarith)
    unfold C
    exact lt_of_lt_of_le (show 1 < 6 * (M:ℝ)^4 by linarith)
      (le_mul_of_one_le_right (by positivity) h17)
  exact mixing K hb A.poincare he z t ht
end Routes
end DirectedMix
