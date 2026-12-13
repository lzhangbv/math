import Bourgain.Event

noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Law
variable {Ω I B : Type} [Fintype Ω] [Fintype I] [Fintype B] (P : Law Ω)
  (A : I → Ω → Finset B) (penalty L : ℝ)

/-- Simultaneous selection. The final information cost is charged directly
against the probability of the retained event in the initial law. -/
theorem select_thresholds (hpen : 0 ≤ penalty) (hL : 0 ≤ L)
    (p : B → ℕ) (hp : ∀ b, Nat.Prime (p b))
    {U K : ℝ} (hK : ∀ i x, ∑ b ∈ A i x, Real.log (p b) ≤ K)
    (hU : 0 < U) (hbudget : penalty * (Fintype.card I * K) ≤ U) :
    ∃ (R : Finset B) (F : Finset Ω) (hf : F.Nonempty),
      -L * Real.log (P.prob F) - 4*((Fintype.card I : ℝ)+L) ≤
        (P.given F hf).objective (restricted A F) penalty R ∧
      ∃ S : I → Finset B → ℝ → Finset ℕ, (∀ i l u q, q ∈ S i l u → Nat.Prime q) ∧
        ∀ u : ℝ, 0 < u → ∀ x ∈ F,
          (∀ i, primeWeight (S i (labels A R i x) u) ≤ Real.exp u * K) ∧
          (∑ i, primeWeight ((A i x).image p \ S i (labels A R i x) u)) ≤ 20*U/u := by
  obtain ⟨E,he,R,h0,hmax,hg⟩ := P.max_event A penalty L hpen
  obtain ⟨G,hG,S,hs⟩ := (P.given E he).common_pools _ _ p hpen hg
    (fun i x => hK i x.val) hU hbudget
  let F := G.image Subtype.val
  have hfe : F ⊆ E := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have hratio : (∑ x ∈ G,(P.given E he).p x) = P.prob F / P.prob E := by
    simp only [given,← sum_div]
    unfold prob F
    rw [sum_image Subtype.val_injective.injOn]
  rw [hratio, le_div_iff₀ (P.prob_pos he)] at hG
  have hhalf : P.prob E ≤ 2 * P.prob F := by linarith [P.prob_pos he]
  have hf : F.Nonempty := by
    by_contra! h
    have hz : P.prob F = 0 := by simp [prob,h]
    linarith [P.prob_pos he]
  have hscore := P.retained_score A penalty L he hfe hhalf hL R h0 (fun T h => hmax T h R)
  rw [P.score_eq A penalty L hf] at hscore
  refine ⟨R,F,hf,by linarith,fun i l u => (S i l u).filter Nat.Prime,
    fun _ _ _ _ h => (mem_filter.mp h).2,?_⟩
  intro u hu x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨hcost,htail⟩ := hs u hu
  constructor
  · exact fun i => (primeWeight_mono (filter_subset _ _)).trans (hcost i y)
  · refine le_trans ?_ (htail y hy)
    refine sum_le_sum fun i _ => primeWeight_mono ?_
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    have hq' : Nat.Prime q := by
      obtain ⟨b,_,rfl⟩ := mem_image.mp h1
      exact hp b
    exact mem_sdiff.mpr ⟨h1,fun he' => h2 (mem_filter.mpr ⟨he',hq'⟩)⟩

end Bourgain.Law
