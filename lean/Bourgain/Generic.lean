import Bourgain.BranchGraph
noncomputable section
open Finset Filter Bourgain.Gauss
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain
variable {r : ℕ} {R : Regime r}

/-- A branch may vary with the pool. Its direction must work for
all values of the free ratio in that pool. -/
structure Branch (R : Regime r) where
  d : Pool R → Direction r
  f : Pool R → Alg → Alg

def Branch.contains (a : Branch R) (w : Obs R) :=
  w.proj (a.d w.P) = a.f w.P (alg w.free)

def CoLarge (R : Regime r) : Filter (Obs R) where
  sets := {s | ∃ D : Finset (Branch R), ∀ w, (∀ a ∈ D, ¬a.contains w) → w ∈ s}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨D,h⟩ hst
    exact ⟨D,fun w hw => hst (h w hw)⟩
  inter_sets := by
    rintro s t ⟨D,h⟩ ⟨E,g⟩
    exact ⟨D ∪ E,fun w hw => ⟨h w fun a ha => hw a (mem_union_left _ ha),
      g w fun a ha => hw a (mem_union_right _ ha)⟩⟩

def Generic (u : Ultrafilter (Obs R)) : Prop :=
  ∀ (d : Pool R → Direction r) (f : Pool R → Alg → Alg),
    ∀ᶠ w : Obs R in u, w.proj (d w.P) ≠ f w.P (alg w.free)

/-- Failure produces a single ultrafilter on *actual* admissible tuples.
Each exclusion may use a completely different function of the pool. -/
theorem generic_of_failure (h : ¬TheoremB) :
    ∃ (r : ℕ) (R : Regime r) (u : Ultrafilter (Obs R)), Generic u := by
  by_contra! hx
  apply h
  intro r R
  have hb : CoLarge R = ⊥ := by
    by_contra hone
    let _ : (CoLarge R).NeBot := neBot_iff.mpr hone
    apply hx r R (Ultrafilter.of (CoLarge R))
    intro d f
    apply Ultrafilter.of_le (CoLarge R)
    let a : Branch R := ⟨d,f⟩
    exact ⟨{a},fun w hw => hw a (mem_singleton_self a)⟩
  obtain ⟨D,hD⟩ := (show ∃ D : Finset (Branch R), ∀ w, (∀ a ∈ D, ¬a.contains w) →
      w ∈ (∅ : Set (Obs R)) from empty_mem_iff_bot.mpr hb)
  refine ⟨D.card,fun P => ⟨D.image (fun a => P.graph (a.d P) (a.f P)),card_image_le,?_⟩⟩
  intro x y z hz
  let w : Obs R := ⟨P,x,y,z,hz⟩
  have he : ∃ a ∈ D, a.contains w := by
    by_contra! hh
    exact hD w hh
  obtain ⟨a,ha,hw⟩ := he
  exact ⟨P.graph (a.d P) (a.f P),mem_image.mpr ⟨a,ha,rfl⟩,w.hits_graph (a.d P) (a.f P) hw⟩

namespace Generic
variable {u : Ultrafilter (Obs R)}

theorem height_const {v : Obs R → QI} {C : ℝ} (hb : ∀ᶠ w in u, height (v w) ≤ C) :
    ∃ a : QI, ∀ᶠ w in u, v w = a := by
  let S := {a : QI | height a ≤ C}
  have : Finite S := (finite_height C).to_subtype
  have hh : ∀ᶠ w in u, ∃ a : S, v w = a.val :=
    hb.mono fun w hw => ⟨⟨_,hw⟩,rfl⟩
  obtain ⟨a,ha⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨a,ha⟩

theorem scale (g : Generic u) : Tendsto (fun w : Obs R => w.P.H) u atTop := by
  rw [tendsto_atTop]
  intro M
  by_contra hh
  have hm := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)
  let o (w : Obs R) := coord (w.z R.first)
  have hmax (w : Obs R) (hw : ¬ M ≤ w.P.H) : R.C * w.P.H ≤ R.C * M :=
    mul_le_mul_of_nonneg_left (not_le.mp hw).le (R.hc.trans R.hC).le
  obtain ⟨a,ha⟩ := height_const (v := fun w => coord w.x / o w) (C := R.C * M)
    (hm.mono fun w hw => by
      apply le_trans _ (hmax w hw)
      simpa [o,Obs.entry,joinTuple] using w.height_le 0 R.first.succ.succ)
  obtain ⟨b,hb⟩ := height_const (v := fun w => coord w.y / o w) (C := R.C * M)
    (hm.mono fun w hw => by
      apply le_trans _ (hmax w hw)
      simpa [o,Obs.entry,joinTuple] using w.height_le (Fin.succ 0) R.first.succ.succ)
  obtain ⟨w,hw,hw',hh'⟩ := (ha.and (hb.and
    (g (fun _ => R.axis) (fun _ _ => alg (-(a+b))⁻¹)))).exists
  apply hh'
  rw [← hw,← hw',← add_div,← neg_div,inv_div]
  simp [Obs.proj,Regime.axis,o]

end Generic
end Bourgain
