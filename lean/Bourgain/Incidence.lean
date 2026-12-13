import Bourgain.Assembly

/-! Incidence sets of the retained bits. Each bit is stored at exactly one
coordinate. Recording all incidences of the bits seen by a row gives
a refinement code of at most m bits per active test. -/
noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Pattern
variable {m : ℕ} {B Ω : Type} [Fintype B] [Fintype Ω]

abbrev Coord (m : ℕ) := {s : Finset (Fin m) // 1 < s.card}
def row (i : Fin m) : Finset (Coord m) := univ.filter fun e => i ∈ e.val
def high (m : ℕ) : Finset (Coord m) := univ.filter fun e => 2 < e.val.card

@[simp] theorem in_row {e : Coord m} {i : Fin m} : e ∈ row i ↔ i ∈ e.val := by simp [row]
@[simp] theorem in_high {e : Coord m} : e ∈ high m ↔ 2 < e.val.card := by simp [high]

theorem twice (m : ℕ) : Rank.Twice (row (m := m)) := by
  intro e
  obtain ⟨i,hi,j,hj,h⟩ := one_lt_card.mp e.property
  exact ⟨i,j,in_row.mpr hi,in_row.mpr hj,h⟩

theorem triple (m : ℕ) : Rank.Triple row (high m) := by
  intro e he
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := two_lt_card.mp (in_high.mp he)
  exact ⟨i,j,k,in_row.mpr hi,in_row.mpr hj,in_row.mpr hk,h⟩

theorem pair {e : Coord m} (he : e ∉ high m) : ∃ i j, i ≠ j ∧ e.val = {i,j} :=
  card_eq_two.mp (by have := e.property;rw [in_high] at he;omega)

theorem shared (m : ℕ) : Rank.SharedPairs row (high m) := by
  intro e he
  obtain ⟨i,j,hij,h⟩ := pair he
  refine ⟨i,j,by simp [h],by simp [h],hij,?_⟩
  intro y hi hj hy
  have hs : e.val ⊆ y.val := by rw [h]; exact insert_subset (in_row.mp hi) (singleton_subset_iff.mpr (in_row.mp hj))
  have hh : e.val.card < y.val.card := card_lt_card ⟨hs,fun h' => hy (Subtype.ext (Subset.antisymm h' hs))⟩
  rw [h,card_pair hij] at hh
  exact in_high.mpr hh

theorem edge (r : ℕ) : (univ \ high (r+2)).Nonempty := by
  let i : Fin (r+2) := ⟨0,by omega⟩
  let j : Fin (r+2) := ⟨1,by omega⟩
  have h : i ≠ j := by simp [i,j]
  refine ⟨⟨{i,j},by rw [card_pair h]; decide⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  rw [in_high];simp [h]

def rate (m : ℕ) := (m : ℝ)*Real.log 2
theorem rate_nn (m : ℕ) : 0 ≤ rate m :=
  mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))

variable (t : Fin m → Ω → Finset B)
def incidence (x : Ω) (b : B) := univ.filter fun i => b ∈ t i x
def data (x : Ω) (e : Coord m) := univ.filter fun b => incidence t x b = e.val
def Paired := ∀ i x b, b ∈ t i x → ∃ j, j ≠ i ∧ b ∈ t j x

def code (i : Fin m) (x : Ω) :=
  (univ ×ˢ t i x).filter fun z : Fin m × B => z.2 ∈ t z.1 x

omit [Fintype Ω] in
theorem coarse_one (hp : Paired t) {i : Fin m} {x y : Ω}
    (h : ∀ e ∈ row i, data t x e = data t y e) : t i x ⊆ t i y := by
  intro b hb
  obtain ⟨j,hj,hb'⟩ := hp i x b hb
  have hi : i ∈ incidence t x b := mem_filter.mpr ⟨mem_univ _,hb⟩
  let e : Coord m := ⟨incidence t x b,one_lt_card.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,hb'⟩,i,hi,hj⟩⟩
  have he : b ∈ data t x e := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [h e (in_row.mpr hi)] at he
  have hv : incidence t y b = incidence t x b := (mem_filter.mp he).2
  rw [← hv] at hi
  exact (mem_filter.mp hi).2

theorem coarse (hp : Paired t) (i : Fin m) (x y : Ω)
    (h : y ∈ Law.atom (data t) (row i) x) : t i y = t i x := by
  have hv := (Law.mem_atom _).mp h
  exact Subset.antisymm (coarse_one t hp hv) (coarse_one t hp fun e he => (hv e he).symm)

theorem injective (hp : Paired t) (hin : Function.Injective (fun x i => t i x)) :
    Function.Injective (data t) := by
  intro x y h
  exact hin (funext fun i => coarse t hp i y x ((Law.mem_atom _).mpr fun e _ => congrFun h e))

theorem refine_row (i : Fin m) (x y : Ω) (h : t i y = t i x)
    (hc : code t i y = code t i x) : y ∈ Law.atom (data t) (row i) x := by
  refine (Law.mem_atom _).mpr fun e he => ?_
  ext b
  simp only [data,mem_filter,mem_univ,true_and]
  by_cases hb : b ∈ t i x
  · have hi : incidence t y b = incidence t x b := by
      ext j
      have hh := Finset.ext_iff.mp hc (j,b)
      simpa [code,incidence,h,hb] using hh
    rw [hi]
  · have h1 : i ∉ incidence t x b := by simp [incidence,hb]
    have h2 : i ∉ incidence t y b := by simp [incidence,h,hb]
    have h3 := in_row.mp he
    grind

omit [Fintype B] in
theorem card_code (i : Fin m) (l : Finset B) :
    ((Law.refinements (t i) (code t i) l).card : ℝ) ≤ Real.exp (rate m * (l.card : ℝ)) := by
  have hs : Law.refinements (t i) (code t i) l ⊆ ((univ : Finset (Fin m)) ×ˢ l).powerset := by
    intro z hz
    simp only [Law.refinements,mem_image,mem_filter] at hz
    obtain ⟨x,⟨_,hx⟩,rfl⟩ := hz
    rw [mem_powerset,← hx]
    exact filter_subset _ _
  have hh := card_le_card hs
  rw [card_powerset,card_product,card_univ,Fintype.card_fin] at hh
  rw [show rate m * (l.card : ℝ) = ((m*l.card : ℕ) : ℝ)*Real.log 2 by unfold rate;push_cast;ring,
    Real.exp_nat_mul,Real.exp_log (by norm_num)]
  exact_mod_cast hh

omit [Fintype Ω] in
theorem toward (hp : Paired t) {i : Fin m} {e : Coord m} (hi : i ∈ e.val) {x y : Ω}
    (h : ∀ d, d ≠ e → data t x d = data t y d) (he : t i x = t i y) :
    data t x e ⊆ data t y e := by
  intro b hb
  have h1 : incidence t x b = e.val := (mem_filter.mp hb).2
  have h2 : b ∈ t i x := (mem_filter.mp (show i ∈ incidence t x b by rw [h1];exact hi)).2
  rw [he] at h2
  by_cases hd : 1 < (incidence t y b).card
  · let d : Coord m := ⟨incidence t y b,hd⟩
    have hb' : b ∈ data t y d := mem_filter.mpr ⟨mem_univ _,rfl⟩
    by_cases hn : d = e
    · exact hn ▸ hb'
    rw [← h d hn] at hb'
    exact False.elim (hn (Subtype.ext (((mem_filter.mp hb').2).symm.trans h1)))
  · exact False.elim (hd (one_lt_card.mpr (by
      obtain ⟨j,hj,hb'⟩ := hp i y b h2
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hb'⟩,i,mem_filter.mpr ⟨mem_univ _,h2⟩,hj⟩)))

theorem distinguish (hp : Paired t) (hin : Function.Injective (data t))
    {i : Fin m} {e : Coord m} (hi : i ∈ e.val) {x y z : Ω}
    (hx : x ∈ Law.atom (data t) (univ.erase e) z)
    (hy : y ∈ Law.atom (data t) (univ.erase e) z) (ht : t i x = t i y) : x = y := by
  have hv (d) (hd : d ≠ e) : data t x d = data t y d :=
    ((Law.mem_atom _).mp hx d (mem_erase.mpr ⟨hd,mem_univ _⟩)).trans
      ((Law.mem_atom _).mp hy d (mem_erase.mpr ⟨hd,mem_univ _⟩)).symm
  apply hin
  funext d
  by_cases hd : d = e
  · subst d
    exact Subset.antisymm (toward t hp hi hv ht)
      (toward t hp hi (fun d hd => (hv d hd).symm) ht.symm)
  · exact hv d hd

theorem fixed (hp : Paired t) {i : Fin m} {e : Coord m} (hi : i ∉ e.val) {x y : Ω}
    (h : x ∈ Law.atom (data t) (univ.erase e) y) : t i x = t i y := by
  refine coarse t hp i y x (Law.atom_anti _ ?_ y h)
  exact fun d hd => mem_erase.mpr ⟨fun he => hi (he ▸ in_row.mp hd),mem_univ _⟩

end Bourgain.Pattern
