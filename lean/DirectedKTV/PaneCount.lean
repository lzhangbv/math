import DirectedKTV.Symbols
import DirectedKTV.PanePath

/-! Bound the weighted number of routes using one transition. Group first
    by the two four-slot arrays, then by L, six local bits and the anchor. -/
noncomputable section
namespace Q8.Sharp
open Repair Kernel Incidence Moves Finset DirectedMix
open scoped Classical
variable {n k : ℕ} {r c : Margin n} {U V : State r c}

def wt (t : Index r c) : ℝ := 1 / den t
theorem den_pos (t : Index r c) : 0 < den t := by
  unfold den
  rw [← Incidence.multiplicity t.fst]
  exact card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

theorem unit_load (S : Finset (Index r c)) (a : Data n)
    (hv : ∀ t ∈ S, Valid a U V t) : ∑ t ∈ S, wt t ≤ 1 := by
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨b,eq⟩ := cancel S a U V hv
    rw [← eq z hz] at b
    have pos : (0:ℝ) < den z := by exact_mod_cast den_pos z
    calc
      _ = ∑ _t ∈ S, 1 / (den z:ℝ) :=
        sum_congr rfl fun t ht => by rw [wt,eq t ht,eq z hz]
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ pos,one_mul]
        exact_mod_cast b
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  norm_num

abbrev SubCode (n : ℕ) := Table n × Bits6 × Bool
def subcode (a : Data n) : SubCode n := (a.L,six a.b a.Z,a.red)
def menu (r c : Margin n) (b : Box n) : Finset (SubCode n) :=
  near r c (b.2 2) (b.2 0) ×ˢ univ

set_option maxRecDepth 3500 in
theorem box_load (S : Finset (Index r c)) (a : Index r c → Data n) (b : Box n)
    (hv : ∀ t ∈ S, Valid (a t) U V t) (hb : ∀ t ∈ S, (a t).b = b) :
    ∑ t ∈ S, wt t ≤ (Fintype.card (State r c):ℝ) * 128 := by
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    have hz' := (hv z hz).order
    rw [hb z hz] at hz'
    have mem (t) (ht : t ∈ S) : subcode (a t) ∈ menu r c b := by
      have h := hv t ht
      unfold menu subcode
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩
      change Raw r c (a t).L (b.2 2) (b.2 0)
      rw [← hb t ht,h.comp]
      exact companion_raw t.fst.1.property t.fst.2.property h.raw h.agree
    rw [← sum_fiberwise_of_maps_to (g:=fun t => subcode (a t)) mem]
    trans ∑ _ ∈ menu r c b, (1:ℝ)
    · apply sum_le_sum
      intro v _
      by_cases hh : (S.filter fun t => subcode (a t) = v).Nonempty
      · obtain ⟨s,hs⟩ := hh
        obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
        apply unit_load (U:=U) (V:=V) _ (a s)
        intro t ht
        obtain ⟨ht₁,ht₂⟩ := mem_filter.mp ht
        have be := (hb t ht₁).trans (hb s hs₁).symm
        have eq := ht₂.trans hs₂.symm
        simp only [subcode,Prod.mk.injEq] at eq
        have ze := restore (hv t ht₁) (hv s hs₁) be eq.2.1
        have ae : a t = a s := by
          have he (p q : Data n) (e₁ : p.b=q.b) (e₂ : p.Z=q.Z) (e₃ : p.L=q.L)
              (e₄ : p.red=q.red) : p=q := by cases p;cases q;congr
          exact he _ _ be ze eq.1 eq.2.2
        rw [← ae]
        exact hv t ht₁
      rw [not_nonempty_iff_eq_empty.mp hh,sum_empty]
      norm_num
    · have card : (menu r c b).card ≤ Fintype.card (State r c) * 128 := by
        rw [menu,card_product,card_univ]
        apply Nat.mul_le_mul (near_count r c hz')
        simp only [Bits6,Fintype.card_prod,Fintype.card_bool];decide
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity

def Contains (U V : State r c) (a b : Fin k ↪ Fin n) :=
  ∀ box : Box n, localTo box U.val V.val → box.1 ∈ arrays a ∧ box.2 ∈ arrays b

theorem two (h : Switch U.val V.val) : ∃ a b : Fin 2 ↪ Fin n, Contains U V a b := by
  obtain ⟨i,j,x,y,h1,h2,h3,h4,h5,h6,h7,h8,_⟩ := h
  have ij : i ≠ j := by rintro rfl; simp [h1] at h4
  have xy : x ≠ y := by rintro rfl; simp [h1] at h2
  have e (i j : Fin n) (ne : i ≠ j) : Function.Injective ![i,j] := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [ne,ne.symm]
  refine ⟨⟨_,e i j ij⟩,⟨_,e x y xy⟩,?_⟩
  intro b g
  have l := g i x (by simp [h1,h5])
  have m := g j y (by simp [h3,h7])
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · intro u;fin_cases u
    · exact l.1
    · exact m.1
  · intro u;fin_cases u
    · exact l.2
    · exact m.2

theorem three (h : Triangle U.val V.val) : ∃ a b : Fin 3 ↪ Fin n, Contains U V a b := by
  obtain ⟨i,j,l,h1,h2,h3,_,_,_,h4,h5,h6,_⟩ := h
  have ij : i ≠ j := by rintro rfl;simp [U.property.diag] at h1
  have jl : j ≠ l := by rintro rfl;simp [U.property.diag] at h2
  have li : l ≠ i := by rintro rfl;simp [U.property.diag] at h3
  have hi : Function.Injective ![i,j,l] := by
    intro a b;fin_cases a <;> fin_cases b <;> simp [ij,jl,li,ij.symm,jl.symm,li.symm]
  refine ⟨⟨_,hi⟩,⟨_,hi⟩,?_⟩
  intro b g
  have d := g i j (by simp [h1,h4])
  have e := g j l (by simp [h2,h5])
  have f := g l i (by simp [h3,h6])
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  · intro u;fin_cases u
    · exact d.1
    · exact e.1
    · exact f.1
  · intro u;fin_cases u
    · exact f.2
    · exact d.2
    · exact e.2

theorem count (S : Finset (Index r c)) (hv : ∀ t ∈ S, ∃ a, Valid a U V t)
    (ab : ∃ a b : Fin k ↪ Fin n, Contains U V a b) :
    ∑ t ∈ S, wt t ≤ (Fintype.card (State r c):ℝ) * 128 *
      ((Nat.descFactorial 4 k:ℝ) * (n:ℝ)^(4-k))^2 := by
  obtain ⟨p,q,tag⟩ := ab
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨fallback,_⟩ := hv z hz
    have existsA (t) : ∃ a, t ∈ S → Valid a U V t := by
      by_cases h : t ∈ S
      · obtain ⟨a,g⟩ := hv _ h
        exact ⟨a,fun _ => g⟩
      exact ⟨fallback,fun g => (h g).elim⟩
    choose a ha using existsA
    let blocks := arrays p ×ˢ arrays q
    have part (t) (ht : t ∈ S) : (a t).b ∈ blocks := mem_product.mpr (tag _ (ha t ht).cover)
    rw [← sum_fiberwise_of_maps_to (g:=fun t => (a t).b) part]
    trans ∑ _ ∈ blocks, (Fintype.card (State r c):ℝ) * 128
    · apply sum_le_sum
      intro b _
      exact box_load _ a b (fun t ht => ha t (mem_filter.mp ht).1)
        (fun _ ht => (mem_filter.mp ht).2)
    have b : blocks.card ≤ (Nat.descFactorial 4 k * n^(4-k))^2 := by
      unfold blocks; rw [card_product,sq]
      exact Nat.mul_le_mul (arrays_card p) (arrays_card q)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity
end Q8.Sharp
