import Bourgain.Duality
import Bourgain.RowEntropy

/-! Closing the entropy estimate by choosing a pair of maximal conditional
entropy. This gives the same constants as averaging over the pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain
variable {Ω X Y L I : Type} [Fintype Ω] [Fintype X] [Fintype I]

def sigma (θ M : ℝ) := min (1 / (2 * (3+4*M))) (θ / (4*M))

theorem sigma_pos {θ M : ℝ} (hθ : 0 < θ) (hM : 0 < M) : 0 < sigma θ M :=
  lt_min (by positivity) (by positivity)

theorem sigma_le {θ M G g S : ℝ} (hθ : 0 < θ) (hM : 0 < M) (hG : 0 ≤ G) (hg : 0 ≤ g)
    (hs : S ≤ (3+4*M)*G + 2*M*g) :
    sigma θ M * S ≤ G/2 + θ/2*g := by
  have h1 : sigma θ M ≤ 1 / (2 * (3+4*M)) := min_le_left _ _
  have h2 : sigma θ M ≤ θ / (4*M) := min_le_right _ _
  have ha := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp h1) hG
  have hb := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp h2) hg
  exact (mul_le_mul_of_nonneg_left hs (sigma_pos hθ hM).le).trans (by linarith)

theorem Rank.find_pair (F : Rank X) (R : I → Finset X) (U : Finset X)
    (ht : Rank.Twice R) (hu : Rank.Triple R U) (hp : Rank.SharedPairs R U)
    (he : (univ \ U).Nonempty) {S θ : ℝ} (hθ : 0 < θ)
    (hS : S ≤ 2*F.H univ + F.gap R univ) :
    ∃ e ∈ univ \ U, sigma θ (univ \ U).card * S ≤
      F.gap R univ / 2 + θ/2 * F.gain e (univ.erase e) := by
  let g (e : X) := F.gain e (univ.erase e)
  obtain ⟨e,he',hmax⟩ := exists_max_image (univ \ U) g he
  have hs := sum_le_card_nsmul (univ \ U) g (g e) hmax
  rw [nsmul_eq_mul] at hs
  have h := F.shared_entropy R ht U hu hp
  change F.H univ ≤ _ + ∑ x ∈ univ \ U, g x at h
  refine ⟨e, he', sigma_le hθ (by exact_mod_cast card_pos.mpr he)
    (F.gap_nonneg R ht _) (F.gain_nonneg _ _) ?_⟩
  unfold g at *
  linarith

variable [Fintype L]

/-- From the normalized operator estimate, row cost, selection inequality and
mass bound to a uniform bound on the original extremal log moment. The constants
Ksel, Kop, Kmass are additive and must be independent of B. -/
theorem Law.close {C : Type} (P : Law Ω) (d : Ω → X → Y) (hd : Function.Injective d)
    (R : I → Finset X) (U : Finset X) (ht : Rank.Twice R) (hu : Rank.Triple R U)
    (hp : Rank.SharedPairs R U) (he : (univ \ U).Nonempty)
    (t : I → Ω → L) (ν : I → L → ℝ)
    (hn : ∀ i l, 0 ≤ ν i l) (hv : ∀ i x, 0 < ν i (t i x)) (hs : ∀ i, ∑ l, ν i l ≤ 1)
    {B Z D θ m cost ℓ c Ksel Kop Kmass : ℝ} (hZ : 0 < Z) (hD : 0 < D) (hθ : 0 < θ)
    (hcost : 0 ≤ cost) (hℓ : 0 ≤ ℓ)
    (code : I → Ω → C) (tax : I → L → ℝ)
    (hcoarse : ∀ i x y, y ∈ Law.atom d (R i) x → t i y = t i x)
    (hrefine : ∀ i x y, t i y = t i x → code i y = code i x → y ∈ Law.atom d (R i) x)
    (hcard : ∀ i l, ((Law.refinements (t i) (code i) l).card : ℝ) ≤ Real.exp (tax i l))
    (htotal : (∑ i, ∑ x, P.p x * tax i (t i x)) ≤ 2*c*cost)
    (hsel : (c+1)*cost + 2*ℓ ≤
      sigma θ (univ \ U).card * (∑ i, P.labelEntropy (t i)) + Ksel)
    (hmass : m * Real.log B - ℓ - Kmass ≤ Real.log Z)
    (hop : Real.log D ≤ (m-2*θ)*Real.log B + Kop)
    (hdual : ∀ e ∈ univ \ U, ∃ A : Ω → ℝ, (∀ x, 0 < A x) ∧
      (∀ x, Z * P.p x = A x * ∏ i, Real.sqrt (ν i (t i x))) ∧
      ∀ y, ∑ x ∈ Law.atom d (univ.erase e) y, (A x / D) ^ (2/θ) ≤ 1) :
    2*θ*Real.log B ≤ Ksel + Kop + Kmass := by
  have hfull : (P.entropyRank d).H univ = P.entropy := P.H_full d hd
  have heq : 2*P.entropy + (P.entropyRank d).gap R univ = ∑ i, P.H d (R i) := by
    rw [Rank.gap, hfull]
    simp only [univ_inter, add_sub_cancel]
    rfl
  have hrow : (∑ i, P.labelEntropy (t i)) ≤ 2*P.entropy + (P.entropyRank d).gap R univ :=
    (sum_le_sum fun i _ => P.row_lower d (R i) (t i) (hcoarse i)).trans_eq heq.symm
  have htax : 2*P.entropy + (P.entropyRank d).gap R univ ≤
      (∑ i, P.labelEntropy (t i)) + 2*c*cost := by
    have hh := sum_le_sum (s := univ) fun i _ =>
      P.row_upper d (R i) (t i) (code i) (tax i) (hrefine i) (hcard i)
    rw [sum_add_distrib] at hh
    rw [heq]
    exact hh.trans (add_le_add le_rfl htotal)
  obtain ⟨e,he',hgain⟩ := (P.entropyRank d).find_pair R U ht hu hp he hθ
    (S := ∑ i, P.labelEntropy (t i)) (by rw [hfull]; exact hrow)
  obtain ⟨A,hA,hz,hf⟩ := hdual e he'
  have hr := P.restore d t ν (univ.erase e) hZ hD hθ A hA hn hv hs hz hf
  rw [Rank.gain, insert_erase (mem_univ e), hfull] at hgain
  change _ ≤ _ + θ/2 * (P.entropy - P.H d (univ.erase e)) at hgain
  linarith

end Bourgain
