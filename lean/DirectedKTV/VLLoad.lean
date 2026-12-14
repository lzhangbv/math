import DirectedKTV.VLCode
import DirectedKTV.VLKeys
/-! Sum the recovery charges and divide the triangle price by n. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Partition Assemble Bridge DirectedMix Finset Sharp Moves
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {U V : State r c}

def kappa (n : ℕ) (U V : State r c) : ℝ :=
  if Switch U.val V.val then 1 else (n:ℝ)

def gross (D : Decode r c) (t : Index r c) (U V : State r c) :=
  ∑ a : Key m with tag D t U V a, Weighted.mult t a.box

def price (n : ℕ) (D : Decode r c) (t : Index r c) (U V : State r c) :=
  gross D t U V / kappa n U V

def load (n : ℕ) (D : Decode r c) (U V : State r c) :=
  ∑ t : Index r c, wt t * price n D t U V

theorem kappa_pos (hn : 0 < n) (U V : State r c) : 0 < kappa n U V := by
  unfold kappa; split <;> positivity

theorem price_nn (n : ℕ) (D : Decode r c) (t : Index r c) (U V : State r c) :
    0 ≤ price n D t U V := by
  unfold price gross kappa
  apply div_nonneg (sum_nonneg fun _ _ => by unfold Weighted.mult; positivity)
  split <;> positivity

theorem load_mul (hn : 0 < n) (D : Decode r c) (U V : State r c)
    (A : Finset (Four m))
    (h : ∀ t a, tag D t U V a → core a ∈ A) :
    load n D U V * kappa n U V ≤ ((keys r c A).card:ℝ) *
      (Fintype.card (State r c) * 4 * (flags U V).card:ℝ) := by
  have sub (t) : univ.filter (tag D t U V) = (keys r c A).filter (tag D t U V) := by
    ext a
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hh => ⟨keys_mem hh.1 (h _ _ hh),hh⟩,And.right⟩
  unfold load price gross
  simp_rw [sum_mul,mul_assoc,div_mul_cancel₀ _ (kappa_pos hn U V).ne',sub,sum_filter,
    mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  trans ∑ _ ∈ keys r c A, (Fintype.card (State r c) * 4 * (flags U V).card:ℝ)
  · apply sum_le_sum
    intro a _
    rw [←sum_filter]
    exact key_load _ _ _ _
  simp only [sum_const,nsmul_eq_mul,mul_assoc,le_refl]

theorem load4 (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (h : Switch U.val V.val) :
    load n D U V ≤ 10000 * (Fintype.card (State r c):ℝ) * (n:ℝ)^3 := by
  let A := fourWords (Reduced.active r) (Reduced.active c) (display U V)
  have b := load_mul hn D U V A (by
    intro t a g
    obtain ⟨p,_,_,_,⟨s,_⟩|⟨s,_⟩⟩ := g
    · exact four_mem p s
    exact (exclusive (A:=U) (B:=V) h s.1).elim)
  have hi : (keys r c A).card ≤ 2 * (n * (n * (625*n))) :=
    (keys_size hr hc A).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (four_size hr hc (display4 h)))))
  simp only [kappa,flags,ite_eq_left h,card_univ,Fintype.card_bool,mul_one] at b
  apply b.trans
  have hi' : ((keys r c A).card:ℝ) ≤ 2*(n*(n*(625*(n:ℝ)))) := by exact_mod_cast hi
  apply (mul_le_mul_of_nonneg_right hi' (by positivity)).trans
  push_cast
  exact le_of_eq (by ring)

theorem load6 (D : Decode r c) (hn : 0 < n)
    (hr : (Reduced.active r).card ≤ n) (hc : (Reduced.active c).card ≤ n)
    (h : Triangle U.val V.val) :
    load n D U V ≤ 48 * (Fintype.card (State r c):ℝ) * (n:ℝ) := by
  let A := sixWords (display U V)
  have hs : ¬Switch U.val V.val := fun g => exclusive (A:=U) (B:=V) g h
  have b := load_mul hn D U V A (by
    intro t a g
    obtain ⟨_,_,_,_,⟨s,_⟩|⟨s,_⟩⟩ := g
    · exact (hs s.1).elim
    exact six_mem s)
  have hi : (keys r c A).card ≤ 2 * (n * (n * 6)) :=
    (keys_size hr hc A).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (six_size h))))
  simp only [kappa,flags,ite_eq_right hs,card_singleton,Nat.cast_one,mul_one] at b
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
  apply b.trans
  have hi' : ((keys r c A).card:ℝ) ≤ 2*(n*((n:ℝ)*6)) := by exact_mod_cast hi
  exact (mul_le_mul_of_nonneg_right hi' (by positivity)).trans (le_of_eq (by ring))

theorem load_zero (n : ℕ) (D : Decode r c)
    (h : ¬Switch U.val V.val) (g : ¬Triangle U.val V.val) : load n D U V = 0 := by
  have no (t a) : ¬tag D t U V a := by
    rintro ⟨_,_,_,_,⟨s,_⟩|⟨s,_⟩⟩
    · exact h s.1
    · exact g s.1
  simp [load,price,gross,no]
end Q8.Rev
