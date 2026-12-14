import DirectedKTV.VCUnoriented
import DirectedKTV.WUCompare

/-! To evaluate the Walsh bound at successive circuit flips, recolour by
all earlier undirected circuits. A circuit is first visited at the least
of the cell numbers of the two components of its oriented lift. This
ordering depends only on the mate map and support of the difference. -/
noncomputable section
namespace Undir.SignCube
open Q8 Q8.Orbit Q8.Incidence Q8.Rev Q8.Partition Q8.Assemble DirectedMix Finset
open Q8.Repair (Margin Table)
open scoped Classical
variable {n : ℕ} {d : Margin n} {t : Lift.Index d} {i : Fin (n^2)}
    {a : Arc n} {D L F : List (Arc n)}

def marked (t : Lift.Index d) (x : Cell n) :=
  H (Lift.full t).fst x.1 x.2 = true

def label (t : Lift.Index d) : Cell n → Fin (n^2) :=
  circuit.key (Lift.full t)

def earlier (i : Fin (n^2)) (t : Lift.Index d) : Signs (n^2) := fun j =>
  decide (∃ x : Cell n, marked t x ∧ label t x = j ∧
    ∀ y : Cell n, marked t y → label t y = i → Mask.cellId n x < Mask.cellId n y)

def prior (i : Fin (n^2)) (t : Lift.Index d) := repaint (earlier i t) t

theorem label_prior (i : Fin (n^2)) (t : Lift.Index d) : label (prior i t) = label t := by
  unfold prior label
  rw [full_repaint]
  exact circuit.same _ _ (circuit.mates _ _)

theorem marked_prior (i : Fin (n^2)) (t : Lift.Index d) : marked (prior i t) = marked t := by
  funext x
  unfold marked prior
  rw [full_repaint]
  change (H (circuit.ends _ _) _ _ = true) = _
  rw [Labelling.sameH]

theorem keys_prior (i : Fin (n^2)) (t : Lift.Index d) : activeKeys (prior i t) = activeKeys t := by
  have e : H (Lift.full (prior i t)).fst = H (Lift.full t).fst := by
    unfold prior
    rw [full_repaint]
    exact circuit.sameH _ _
  unfold activeKeys
  rw [e,show circuit.key (Lift.full (prior i t)) = circuit.key (Lift.full t) from label_prior i t]

theorem prior_inv (i : Fin (n^2)) : Function.Involutive (prior (d:=d) i) := by
  intro t
  have e : earlier i (prior i t) = earlier i t := by unfold earlier; rw [marked_prior,label_prior]
  change repaint (earlier i (prior i t)) (prior i t) = t
  rw [e]
  exact invol _ _

def segment (f : State d → ℝ) (t : Lift.Index d) (i : Fin (n^2)) :=
  diff f (prior i t).fst.1 (SignCube.flip (prior i t) i)

theorem cube_prior (f : State d → ℝ) :
    (∑ x, ∑ y, diff f x y) ≤ ∑ t : Lift.Index d,
      Lift.wt t * ∑ i ∈ activeKeys t, segment f t i := by
  apply (cube f).trans
  apply le_of_eq
  -- Extend to a product of fixed finite types before changing variables.
  have extend (u : Lift.Index d) (g : Fin (n^2) → ℝ) :
      (∑ j ∈ activeKeys u, g j) = ∑ j, if j ∈ activeKeys u then g j else 0 := by
    rw [←sum_filter];simp
  change (∑ u : Lift.Index d, Lift.wt u * ∑ i ∈ activeKeys u,
      diff f u.fst.1 (SignCube.flip u i)) = ∑ u : Lift.Index d, Lift.wt u * ∑ i ∈ activeKeys u, segment f u i
  simp_rw [extend,mul_sum]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  apply sum_congr rfl
  intro j _
  symm
  let e : Lift.Index d ≃ Lift.Index d := ⟨prior j,prior j,prior_inv j,prior_inv j⟩
  apply Fintype.sum_equiv e
  intro u
  change _ = Lift.wt (prior j u) * (if j ∈ activeKeys (prior j u) then
    diff f (prior j u).fst.1 (SignCube.flip (prior j u) j) else 0)
  rw [keys_prior,show Lift.wt (prior j u) = Lift.wt u from same_weight _ _]
  rfl

theorem on_arc (o : Ordered (Lift.full t) D) (ha : a ∈ D) {x : Cell n} (hx : a.used x.1 x.2)
    (y : Cell n) :
    label t y = label t x ↔ a.used y.1 y.2 ∨ a.used y.2 y.1 := by
  rw [eq_comm]
  unfold label
  rw [key_iff]
  exact or_congr (o.component a ha x hx y).symm
    ((o.component a ha x hx y.swap).trans
      ⟨fun g => by simpa using Lift.swap_reach g, fun g => by simpa using Lift.swap_reach g⟩).symm

theorem active_first (o : Ordered (Lift.full t) D) (hi : i ∈ activeKeys t) :
    ∃ a ∈ D, ∃ x : Cell n, a.used x.1 x.2 ∧ label t x = i ∧
      (∀ y : Cell n, marked t y → label t y = i → Mask.cellId n x ≤ Mask.cellId n y) := by
  let S := univ.filter (fun x : Cell n => marked t x ∧ label t x = i)
  have ne : S.Nonempty := by
    obtain ⟨x,h,k⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,k⟩⟩
  obtain ⟨x,hx,hm⟩ := S.exists_min_image (Mask.cellId n) ne
  obtain ⟨hu,hk⟩ := (mem_filter.mp hx).2
  obtain ⟨a,ha,h⟩ := o.plan.cover _ _ ((diff_iff _ _ _).mp hu)
  exact ⟨a,ha,x,h,hk,fun y hy e => hm y (mem_filter.mpr ⟨mem_univ _,hy,e⟩)⟩

theorem prior_test (o : Ordered (Lift.full t) D) (eq : D = L ++ a :: F)
    {x : Cell n} (hx : a.used x.1 x.2) (ki : label t x = i)
    (mn : ∀ y : Cell n, marked t y → label t y = i → Mask.cellId n x ≤ Mask.cellId n y)
    (y : Cell n) :
    earlier i t (label t y) = true ↔ covered L y.1 y.2 ∨ covered L y.2 y.1 := by
  have ha : a ∈ D := by simp [eq]
  have act (b : Arc n) (hb : b ∈ D) (z : Cell n) (hz : b.used z.1 z.2) : marked t z :=
    (diff_iff _ _ _).mpr ((o.plan.valid b hb).diff _ _ hz)
  have kx := key_eq (x:=x) hx (fun z hz => mn z (act a ha z hz)
    (((on_arc o ha hx z).mpr (.inl hz)).trans ki))
  have hs := o.sorted
  rw [eq,List.pairwise_append,List.pairwise_cons] at hs
  unfold earlier
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨z,hz,kz,p⟩
    obtain ⟨b,hb,hu⟩ := o.plan.cover _ _ ((diff_iff _ _ _).mp hz)
    have lt : key b < key a := lt_of_le_of_lt (key_spec (x:=z) hu).2
      (by rw [←kx]; exact p x (act _ ha x hx) ki)
    have mem : b ∈ L := by
      rw [eq,List.mem_append,List.mem_cons] at hb
      rcases hb with h|rfl|h
      · exact h
      · exact (lt_irrefl _ lt).elim
      exact (lt_asymm lt (hs.2.1.1 b h)).elim
    exact ((on_arc o hb hu y).mp kz.symm).imp (fun h => ⟨b,mem,h⟩) (fun h => ⟨b,mem,h⟩)
  intro h
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ L, b.used y.1 y.2 ∨ b.used y.2 y.1 := by
    rcases h with ⟨b,hb,h⟩|⟨b,hb,h⟩
    · exact ⟨b,hb,.inl h⟩
    exact ⟨b,hb,.inr h⟩
  obtain ⟨z,hz,kz⟩ : ∃ z : Cell n, b.used z.1 z.2 ∧ (Mask.cellId n z).val = key b := by
    rcases hb' with h|h
    · exact (key_spec (x:=y) h).1
    exact (key_spec (x:=y.swap) h).1
  have mem : b ∈ D := by simp [eq,hb]
  refine ⟨z,act b mem z hz,((on_arc o mem hz y).mpr hb').symm,?_⟩
  intro w hw kw
  apply lt_of_lt_of_le _ (mn w hw kw)
  change (Mask.cellId n z).val < (Mask.cellId n x).val
  rw [kz,kx]
  exact hs.2.2 b hb a (by simp)

end Undir.SignCube
