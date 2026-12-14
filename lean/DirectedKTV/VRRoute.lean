import DirectedKTV.VRArc
import DirectedKTV.VLPI

/-! Sum along the ordered decomposition. The price of all arcs together
is at most 3 n². Decoding at the negative neighbour identifies which
arcs have already been flipped. -/
noncomputable section
namespace Q8.Rev
open Grid Bridge Intervals Repair Moves Assemble Orbit Incidence Partition Kernel Sharp Tight Finset
open scoped Classical
variable {m n : ℕ} {r c : Margin m} {t : Index r c} {g : Table m → ℝ}
  {d : Arc m} {D L F : List (Arc m)}

theorem one_arc (o : Ordered t D) (eq : D=L++d::F)
    (hA : Exact r c (state t.fst.1.val L)) (hg : lip n decoder t g) :
    Exact r c (state t.fst.1.val (L ++ [d])) ∧
    g (state t.fst.1.val L) - g (state t.fst.1.val (L ++ [d])) ≤ arcFee n t d := by
  let A := state t.fst.1.val L
  have hd := o.plan.valid d (by simp [eq])
  obtain ⟨st,finish⟩ := o.plan.active eq
  have hc : Compatible t.fst.1.val t.fst.2.val A := by
    intro i j hij
    have no : ¬covered L i j := by
      rintro ⟨g,hg,hu⟩
      exact (o.plan.valid g (by simp [eq,hg])).diff i j hu hij
    simp [A,state,no]
  have raw (w : Corner) (hw : Inside d.p d.q w) :
      Raw r c (d.grid A w) (d.a w.1) (d.b w.2) :=
    (raw_intervals (u:=d.u) (v:=d.v) hA hc hd.hs st w hw).1
  have hs : point d A (0,0) = A := (fixed (raw _ (show Inside d.p d.q (0,0)
      from ⟨Nat.zero_le _,Nat.zero_le _⟩)) (by simp [hd.hs])).2.2.1 hd.hs
  have ht := fixed (raw (d.p,d.q) ⟨le_rfl,le_rfl⟩) (by simp [hd.ht])
  have he : point d A (d.p,d.q) = state t.fst.1.val (L ++ [d]) :=
    (ht.2.2.1 hd.ht).trans finish
  refine ⟨he ▸ (show Exact r c (point d A (d.p,d.q)) from ht.1),?_⟩
  have est := grid c hd (fun w => g (point d A w)) (horFee n t d) (verFee n t d)
    (fun _ _ => toll_nn _ _ _ _ _ _) (fun _ _ => toll_nn _ _ _ _ _ _)
    (fun _ _ _ => hleg o eq st raw hg) (fun _ _ _ => vleg o eq st raw hg)
  rw [hs,he] at est
  exact est

theorem price_route (hr : (Reduced.active r).card ≤ n)
    (t : Index r c) (g : Table m → ℝ) (hg : lip n decoder t g) :
    g t.fst.1.val - g t.fst.2.val ≤ 3*(n:ℝ)^2 := by
  obtain ⟨D,o⟩ := ordered_exists t (orbit_arc t)
  have go (F L : List (Arc m)) (eq : D=L++F) (hA : Exact r c (state t.fst.1.val L)) :
      g (state t.fst.1.val L) - g t.fst.2.val ≤ (F.map (arcFee n t)).sum := by
    induction F generalizing L with
    | nil =>
      rw [List.append_nil] at eq
      subst L
      simp [o.plan.final]
    | cons d F ih =>
      obtain ⟨hB,w⟩ := one_arc o eq hA hg
      have nx := ih (L ++ [d]) (by simpa using eq) hB
      rw [List.map_cons,List.sum_cons]
      exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add w nx)
  have hs : state t.fst.1.val [] = t.fst.1.val := by funext i j; simp [state,covered]
  have sub (i j) (h : H t.fst i j = true) : i ∈ Reduced.active r := by
    have ne := (diff_iff t i j).mp h
    by_cases e : t.fst.1.val i j = true
    · exact (Reduced.occupied_active (A:=t.fst.1) e).1
    have e' : t.fst.2.val i j = true := by
      cases h' : t.fst.2.val i j <;> simp_all
    exact (Reduced.occupied_active (A:=t.fst.2) e').1
  refine le_trans ?_ (budget n o (Reduced.active r) sub hr)
  simpa only [hs] using go D [] (by simp) (by rw [hs]; exact t.fst.1.property)

theorem binary_comparison (hr : (Reduced.active r).card ≤ n)
    (hc : (Reduced.active c).card ≤ n) : Comparison n r c := by
  by_cases hn : 0 < n
  · exact comparison n decoder hn hr hc (price_route hr)
  have eq (U V : State r c) : U=V := by
    apply Subtype.ext
    funext i j
    have hi : i ∉ Reduced.active r := by
      intro hi
      have := card_pos.mpr (show (Reduced.active r).Nonempty from ⟨i,hi⟩)
      omega
    rw [Reduced.inactive_rows U i hi,Reduced.inactive_rows V i hi]
  intro f
  have dz (U V) : DirectedMix.diff f U V = 0 := by simp [DirectedMix.diff,eq U V]
  simp [dz]
end Q8.Rev
