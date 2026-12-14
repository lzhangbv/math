import DirectedKTV.Routes
import DirectedKTV.Pairing

/- A collision class is indexed by the transition and its public record.
All weights are generated from the endpoint fibres. -/
noncomputable section
namespace DirectedMix
open Finset
variable {S R : Type} [Fintype S] [DecidableEq S] [Fintype R] {M : ℕ}
variable {K : Chain S}
def sameRecord (p : R → ℕ → S) (len : R → ℕ) (code : S × S → R → Code S M)
    (e : S × S) (c : Code S M) : Finset R :=
  univ.filter fun r => e ∈ edges (p r) (len r) ∧ code e r = c

def routeOfBound (p : R → ℕ → S) (len : R → ℕ)
    (bound : ∀ r, len r ≤ 3*M^2)
    (simple : ∀ r, Set.InjOn (fun i => (p r i,p r (i+1))) ↑(range (len r)))
    (cap : ∀ r e, e ∈ edges (p r) (len r) → 1 ≤ 2*(M:ℝ)^2 * K.P e.1 e.2)
    (full : ∀ z : S × S, ∃ r, (p r 0,p r (len r)) = z)
    (den : R → ℕ)
    (mass : ∀ (z : S × S) r, (p r 0,p r (len r)) = z →
      (univ.filter (fun a : R => (p a 0,p a (len a)) = z)).card = den r)
    (code : S × S → R → Code S M)
    (block : ∀ e c, ∃ d : ℕ, (sameRecord p len code e c).card ≤ d ∧
      ∀ r ∈ sameRecord p len code e c, den r = d) : Routes K M R := by
  classical
  let T := sameRecord p len code
  let serial (e : S × S) (c : Code S M) (r : R) :=
    if h : r ∈ T e c then ((Fintype.equivFin ↥(T e c)) ⟨r,h⟩).val else 0
  have mem (e : S × S) (r : R) (h : e ∈ edges (p r) (len r)) : r ∈ T e (code e r) :=
    mem_filter.mpr ⟨mem_univ _,h,rfl⟩
  refine ⟨p,len,bound,simple,cap,den,?_,mass,full,code,
    fun e r => serial e (code e r) r,?_,?_,?_⟩
  · intro r
    rw [← mass _ r rfl]
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  · intro e r h
    obtain ⟨d,hd,eq⟩ := block e (code e r)
    have hm := mem e r h
    rw [eq r hm]
    apply lt_of_lt_of_le _ hd
    simp only [serial,dite_eq_left hm]
    exact (Fintype.card_coe (T e (code e r))) ▸
      ((Fintype.equivFin ↥(T e (code e r))) ⟨r,hm⟩).isLt
  · intro e r s hr hs he
    obtain ⟨d,_,eq⟩ := block e (code e s)
    have hm := mem e r hr
    rw [he] at hm
    exact (eq r hm).trans (eq s (mem e s hs)).symm
  · intro e r s hr hs he hc
    have hm := mem e r hr
    rw [he] at hm hc
    simp only [serial,dite_eq_left hm,dite_eq_left (mem e s hs)] at hc
    exact congrArg Subtype.val ((Fintype.equivFin ↥(T e (code e s))).injective
      (Fin.ext hc))

variable {Z : Type} [Fintype Z] [DecidableEq Z] {B : Z → Type} [∀ z, Fintype (B z)]

def fibreEquiv (z : Z) : {t : Sigma B // t.fst = z} ≃ B z where
  toFun t := t.property ▸ t.val.snd
  invFun b := ⟨⟨z,b⟩,rfl⟩
  left_inv t := by rcases t with ⟨⟨a,b⟩,h⟩; cases h; rfl
  right_inv _ := rfl

theorem fibre_card (z : Z) :
    (univ.filter fun t : Sigma B => t.fst = z).card = Fintype.card (B z) := by
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (fibreEquiv z)
end DirectedMix
