import DirectedKTV.FPairs
import DirectedKTV.FBase

/-! A marked pair at each of the two row steps discounts the record count.
The discount remains valid for distinct pairs in a common row. -/
noncomputable section
namespace Q8.Weighted
open Repair Kernel Incidence Orbit Assemble Partition Sharp Tight Finset DirectedMix.Pairing
open scoped Classical
variable {n : ℕ} {r c : Margin n} {U V : State r c}

set_option maxRecDepth 3500 in
theorem two_load (T : Finset (Index r c)) (z : Data n) (q : Box n)
    (hv : ∀ t ∈ T, Valid z U V t) (pins : ∀ t ∈ T, Pins t q) :
    ∑ t ∈ T, wt t * mult t q ≤ 2 := by
  by_cases h : T.Nonempty
  · obtain ⟨t₀,ht₀⟩ := h
    let B := delta z.Z z.L
    have he (t : ↥T) : H t.val.fst = B := (hv _ t.property).support
    have hm (t : ↥T) (v : Incidence.V n) (i : D B v) : bit B v (atCell t.val v i) = true := by
      have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
      exact (congrArg (fun X => bit X v (atCell t.val v i)) (he t).symm).trans
        (atCell_mem _ _ _ h)
    let p : ↥T → ∀ v, D B v → D B v := fun t v i => ⟨atCell t.val v i,hm t v i⟩
    have hi : ∀ t v, Function.Involutive (p t v) :=
      fun t v i => Subtype.ext (atCell_inv t.val v i)
    have hd : Function.Injective p := by
      intro t s hp
      apply Subtype.ext
      apply recover (hv _ t.property) (hv _ s.property)
      funext v i
      by_cases h : bit B v i = true
      · exact congrArg Subtype.val (congrFun (congrFun hp v) ⟨i,h⟩)
      · have ht : bit (H t.val.fst) v i ≠ true := by rw [he t]; exact h
        have hs : bit (H s.val.fst) v i ≠ true := by rw [he s]; exact h
        simp only [atCell,dite_eq_right ht,dite_eq_right hs]
    let b := fun v (i : D B v) => z.good v i
    have hc : ∀ t v i, b v (p t v i) ≠ b v i := by
      intro t v i
      have h : bit (H t.val.fst) v i.val = true := by rw [he t]; exact i.property
      exact (hv _ t.property).opp v i h
    let v : Incidence.V n := .inl (q.1 0)
    let w : Incidence.V n := .inl (q.1 1)
    let s : ↥T := ⟨t₀,ht₀⟩
    let i : D B v := ⟨q.2 0,by rw [← he s]; exact (pins t₀ ht₀).ha⟩
    let x : D B w := ⟨q.2 2,by rw [← he s]; exact (pins t₀ ht₀).hb⟩
    have f (t : ↥T) : p t v i = p s v i :=
      Subtype.ext ((pins t.val t.property).first.trans (pins t₀ ht₀).first.symm)
    have g (t : ↥T) : p t w x = p s w x :=
      Subtype.ext ((pins t.val t.property).second.trans (pins t₀ ht₀).second.symm)
    let forget (u : Sigma (D B)) := (Sum.elim id id u.fst,u.snd.val)
    have hx : (⟨v,i⟩ : Sigma (D B)) ≠ ⟨w,x⟩ :=
      fun e => (pins t₀ ht₀).sep (congrArg forget e)
    have hy : (⟨v,i⟩ : Sigma (D B)) ≠ ⟨w,p s w x⟩ := by
      intro e
      apply (pins t₀ ht₀).sep'
      rw [← (pins t₀ ht₀).second]
      exact congrArg forget e
    have count := two_fixed_bound (D B) b p hi hc hd v w i (p s v i) x (p s w x) f g hx hy
    rw [Fintype.card_coe] at count
    have pos : (0:ℝ) < F (D B) := by
      have e := den_pos t₀
      unfold den at e
      rw [(hv t₀ ht₀).support] at e
      exact_mod_cast e
    let a := Fintype.card (D B v)/2
    let d := Fintype.card (D B w)/2
    calc
      _ = ∑ _t ∈ T, (a:ℝ) * (d:ℝ) / (F (D B):ℝ) := by
        apply sum_congr rfl
        intro t ht
        unfold wt den mult deg
        rw [(hv t ht).support,div_mul_eq_mul_div, one_mul]
      _ ≤ 2 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,← mul_assoc,div_le_iff₀ pos]
        exact_mod_cast count
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  norm_num

set_option maxRecDepth 3500 in
theorem marked_load (S : Finset (Index r c)) (a : Index r c → Data n) (b : Box n)
    (hv : ∀ t ∈ S, Valid5 (a t) U V t) (hb : ∀ t ∈ S, (a t).b = b)
    (pins : ∀ t ∈ S, Pins t b) :
    ∑ t ∈ S, wt t * mult t b ≤ (Fintype.card (State r c):ℝ) * 128 := by
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    have hz' := (hv z hz).1.order
    rw [hb z hz] at hz'
    have mem (t) (ht : t ∈ S) : smallcode (a t) ∈ menu5 r c b := by
      have h := hv t ht
      unfold menu5 smallcode
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      change Raw r c (a t).L (b.2 2) (b.2 0)
      rw [← hb t ht,h.1.comp]
      exact companion_raw t.fst.1.property t.fst.2.property h.1.raw h.1.agree
    rw [← sum_fiberwise_of_maps_to (g:=fun t => smallcode (a t)) mem]
    trans ∑ _ ∈ menu5 r c b, (2:ℝ)
    · apply sum_le_sum
      intro v _
      by_cases hh : (S.filter fun t => smallcode (a t) = v).Nonempty
      · obtain ⟨s,hs⟩ := hh
        obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
        refine two_load (U:=U) (V:=V) _ (a s) b ?_ (fun t ht => pins t (mem_filter.mp ht).1)
        intro t ht
        obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht
        have be := (hb t ht₁).trans (hb s hs₁).symm
        have eq := ht₂.trans hs₂.symm
        simp only [smallcode,Prod.mk.injEq] at eq
        have ze := restore5 (hv t ht₁) (hv s hs₁) be eq.2.1
        have ae : a t = a s := by
          have he (p q : Data n) (e₁ : p.b=q.b) (e₂ : p.Z=q.Z) (e₃ : p.L=q.L)
              (e₄ : p.red=q.red) : p=q := by cases p;cases q;congr
          exact he _ _ be ze eq.1 eq.2.2
        rw [← ae]
        exact (hv t ht₁).1
      rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
      norm_num
    · have card : (menu5 r c b).card ≤ Fintype.card (State r c) * 64 := by
        rw [menu5,card_product,card_univ]
        apply Nat.mul_le_mul (near_count r c hz')
        simp only [Bits5,Fintype.card_prod,Fintype.card_bool];decide
      rw [sum_const,nsmul_eq_mul, show (128:ℝ) = 64*2 by norm_num, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity


theorem box_bound (x y : State r c) (b : Box n) :
    (∑ t : Index r c with tag t x y b, Sharp.wt t * mult t b) ≤
      (Fintype.card (State r c):ℝ) * 128 := by
  let S := univ.filter fun t => tag t x y b
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨fallback,_⟩ := (mem_filter.mp hz).2.2.2
    have existsA (t) : ∃ a, t ∈ S → Valid5 a x y t ∧ a.b = b := by
      by_cases h : t ∈ S
      · obtain ⟨a,g⟩ := (mem_filter.mp h).2.2.2
        exact ⟨a,fun _ => g⟩
      exact ⟨fallback,fun g => (h g).elim⟩
    choose a ha using existsA
    exact marked_load (U:=x) (V:=y) S a b (fun t ht => (ha t ht).1)
        (fun t ht => (ha t ht).2) (fun _ ht => (mem_filter.mp ht).2.2.1)
  change ∑ t ∈ S, wt t * mult t b ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity

end Q8.Weighted
