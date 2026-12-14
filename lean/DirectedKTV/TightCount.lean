import DirectedKTV.Five
import DirectedKTV.PaneCount
noncomputable section
namespace Q8.Tight
open Sharp Repair Kernel Incidence Moves Finset DirectedMix
open scoped Classical
variable {n k : ℕ} {r c : Margin n} {U V : State r c}
abbrev SmallCode (n : ℕ) := Table n × Bits5 × Bool
def smallcode (a : Data n) : SmallCode n := (a.L,five a.b a.Z,a.red)
def menu5 (r c : Margin n) (b : Box n) : Finset (SmallCode n) :=
  near r c (b.2 2) (b.2 0) ×ˢ univ

set_option maxRecDepth 3500 in
theorem box_load5 (S : Finset (Index r c)) (a : Index r c → Data n) (b : Box n)
    (hv : ∀ t ∈ S, Valid5 (a t) U V t) (hb : ∀ t ∈ S, (a t).b = b) :
    ∑ t ∈ S, wt t ≤ (Fintype.card (State r c):ℝ) * 64 := by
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
    trans ∑ _ ∈ menu5 r c b, (1:ℝ)
    · apply sum_le_sum
      intro v _
      by_cases hh : (S.filter fun t => smallcode (a t) = v).Nonempty
      · obtain ⟨s,hs⟩ := hh
        obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
        apply unit_load (U:=U) (V:=V) _ (a s)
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
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity

theorem count5 (S : Finset (Index r c)) (hv : ∀ t ∈ S, ∃ a, Valid5 a U V t)
    (ab : ∃ a b : Fin k ↪ Fin n, Contains U V a b) :
    ∑ t ∈ S, wt t ≤ (Fintype.card (State r c):ℝ) * 64 *
      ((Nat.descFactorial 4 k:ℝ) * (n:ℝ)^(4-k))^2 := by
  obtain ⟨p,q,tag⟩ := ab
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨fallback,_⟩ := hv z hz
    have existsA (t) : ∃ a, t ∈ S → Valid5 a U V t := by
      by_cases h : t ∈ S
      · obtain ⟨a,g⟩ := hv _ h
        exact ⟨a,fun _ => g⟩
      exact ⟨fallback,fun g => (h g).elim⟩
    choose a ha using existsA
    let blocks := arrays p ×ˢ arrays q
    have part (t) (ht : t ∈ S) : (a t).b ∈ blocks := mem_product.mpr (tag _ (ha t ht).1.cover)
    rw [← sum_fiberwise_of_maps_to (g:=fun t => (a t).b) part]
    trans ∑ _ ∈ blocks, (Fintype.card (State r c):ℝ) * 64
    · apply sum_le_sum
      intro b _
      exact box_load5 _ a b (fun t ht => ha t (mem_filter.mp ht).1)
        (fun _ ht => (mem_filter.mp ht).2)
    have b : blocks.card ≤ (Nat.descFactorial 4 k * n^(4-k))^2 := by
      unfold blocks; rw [card_product,sq]
      exact Nat.mul_le_mul (arrays_card p) (arrays_card q)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast b) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity
end Q8.Tight
