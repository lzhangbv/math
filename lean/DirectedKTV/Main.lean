import DirectedKTV.Proposal
import DirectedKTV.Transfer

/- The user-facing theorem, with the process defined directly by sampling.
   The second theorem applies when the two published transition lower bounds
   (6.1) and (6.2) are supplied, irrespective of additional legal moves. -/
noncomputable section
namespace Q8
open Repair Kernel Moves Proposal DirectedMix
variable {n : ℕ} {r c : Margin n}

/-- Law obtained by actually sampling the two branches and retaining failures. -/
def process (z : State r c) : ℕ → State r c → ℝ
  | 0 => fun x => if x = z then 1 else 0
  | t+1 => fun y => ∑ x, process z t x * sample x y

theorem process_eq (z : State r c) (t : ℕ) :
    process z t = law (chain r c) z t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [process,ih,law_forward]
    simp_rw [sample_eq_kernel]

theorem tiny (hn : n < 3) (X Y : State r c) : X = Y := by
  apply Subtype.ext
  funext i j
  by_cases h : i = j
  · subst j
    rw [X.property.diag,Y.property.diag]
  have row_eq (A : State r c) : (A.val i j).toNat = r i := by
    rw [← A.property.rows i,row,Finset.sum_eq_single j]
    · intro b _ hb
      have : b = i := by omega
      simp [this,A.property.diag]
    · simp
  have hb := (row_eq X).trans (row_eq Y).symm
  revert hb
  cases X.val i j <;> cases Y.val i j <;> decide

theorem singleton (z : State r c) (h : Fintype.card (State r c) = 1) (t : ℕ) :
    tv (chain r c) z t = 0 := by
  obtain ⟨v,hv⟩ := Fintype.card_eq_one_iff.mp h
  have e (x : State r c) : law (chain r c) z t x = 1 := by
    have hs := law_sum (chain r c) z t
    rw [Finset.sum_eq_single x (fun a _ ha => (ha ((hv a).trans (hv x).symm)).elim)
      (by simp)] at hs
    exact hs
  simp [tv,center,e,h]

/-- No assumptions other than the existence of the starting realization and the
    stated integer time. This includes the degenerate cases n = 0, 1, 2. -/
theorem directed_switch_mixing (z : State r c) (t : ℕ) (ht : 786432 * n^44 ≤ t) :
    (∑ x, |process z t x - 1 / (Fintype.card (State r c) : ℝ)|) / 2 ≤ 1/4 := by
  rw [process_eq]
  by_cases h : 3 ≤ n
  · exact quarter_mixing h z t ht
  · change tv (chain r c) z t ≤ 1/4
    have hc := Fintype.card_eq_one_iff.mpr ⟨z,fun y => tiny (by omega) y z⟩
    rw [singleton z hc]
    norm_num

theorem published_rates (hn : 3 ≤ n) (J : Chain (State r c))
    (hs : ∀ x y : State r c, Switch x.val y.val → 1/(4*(n.choose 2:ℝ)^2) ≤ J.P x y)
    (ht : ∀ x y : State r c, Triangle x.val y.val → 1/(24*(n.choose 3:ℝ)^2) ≤ J.P x y) :
    Rates J := by
  have step (x y : State r c) (b : ℝ) (hb : 0 < b) (h : 1 / b ≤ J.P x y)
      (hle : b ≤ 24*(n:ℝ)^6) : 1 ≤ 24*(n:ℝ)^6 * J.P x y := by
    rw [div_le_iff₀ hb,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right hle (J.nn _ _))
  have h3 : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have h2 : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
  have hh (k : ℕ) (hk : k ≤ 3) : (n.choose k:ℝ)^2 ≤ (n:ℝ)^6 := by
    have hl : n.choose k ≤ n^3 := (Nat.choose_le_pow n k).trans
      (Nat.pow_le_pow_right (by omega) hk)
    have hg : (n.choose k:ℝ) ≤ (n:ℝ)^3 := by exact_mod_cast hl
    exact (pow_le_pow_left₀ (by positivity) hg 2).trans_eq (by rw [← pow_mul])
  constructor
  · intro x y h
    exact step x y _ (by positivity) (hs x y h) (by linarith [hh 2 (by decide),sq_nonneg (n.choose 2:ℝ)])
  · intro x y h
    exact step x y _ (by positivity) (ht x y h) (by linarith [hh 3 le_rfl])

theorem unified_quarter (hn : 3 ≤ n) (J : Chain (State r c))
    (hs : ∀ x y : State r c, Switch x.val y.val → 1/(4*(n.choose 2:ℝ)^2) ≤ J.P x y)
    (ht : ∀ x y : State r c, Triangle x.val y.val → 1/(24*(n.choose 3:ℝ)^2) ≤ J.P x y)
    (z : State r c) (t : ℕ) (h : 9437184 * n^46 ≤ t) : tv J z t ≤ 1/4 :=
  alternate_quarter hn J (published_rates hn J hs ht) z t h
end Q8
