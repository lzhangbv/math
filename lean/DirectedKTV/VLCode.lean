import DirectedKTV.VRRepair
import DirectedKTV.VLRecover

/-! A fixed key, a feasible companion count and two bits suffice.
The extra endpoint bit is omitted for triangles. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Incidence Orbit Partition Assemble Bridge DirectedMix Finset Sharp Moves
open scoped Classical
variable {m : ℕ} {r c : Margin m} {U V : State r c} {a : Key m} {D : Decode r c}

/-- An actual feasible companion encodes every raw companion.
We can index by the raw preimage since the repair is injective. -/
theorem companion_bound (r c : Margin m) {x y : Fin m} (ho : c y ≤ c x) :
    (near r c x y).card ≤ Fintype.card (State r c) := by
  let enc : ↥(near r c x y) → State r c := fun A =>
    ⟨fixAt A.val x y, (fixed (r:=r) (c:=c) (mem_filter.mp A.property).2 ho).1⟩
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective enc
  intro A B he
  exact Subtype.ext (injective_repair r c ho (mem_filter.mp A.property).2
    (mem_filter.mp B.property).2 (congrArg Subtype.val he))

def flags (U V : State r c) : Finset Bool :=
  if Switch U.val V.val then univ else {true}

def endpoint (D : Decode r c) (U V : State r c) (a : Key m) (b : Bool) :=
  if b then D a true U else D a false V

def codeSpace (U V : State r c) (a : Key m) :=
  near r c (a.box.2 2) (a.box.2 0) ×ˢ (univ : Finset Bool) ×ˢ flags U V

def decodeData (D : Decode r c) (U V : State r c) (a : Key m)
    (q : Table m × Bool × Bool) : Data m :=
  ⟨a.box,endpoint D U V a q.2.2,q.1,q.2.1⟩

theorem extract_code {t : Index r c} (h : tag D t U V a) :
    ∃ q ∈ codeSpace U V a, ValidNoLoc (decodeData D U V a q) t := by
  obtain ⟨_,d,g,hb,e⟩ := h
  have hl : d.L ∈ near r c (a.box.2 2) (a.box.2 0) := by
    rw [←hb,g.comp]
    exact mem_filter.mpr ⟨mem_univ _,companion_raw t.fst.1.property t.fst.2.property g.raw g.agree⟩
  have hz : ∃ b ∈ flags U V, d.Z = endpoint D U V a b := by
    rcases e with ⟨⟨sw,_⟩,u|v⟩|⟨_,w⟩
    · exact ⟨true,by simp [flags,sw],u⟩
    · exact ⟨false,by simp [flags,sw],v⟩
    · exact ⟨true,by unfold flags;split <;> simp,w⟩
  obtain ⟨b,hm,eq⟩ := hz
  let q := (d.L,d.red,b)
  have out : decodeData D U V a q = d := by
    simp only [decodeData,q,←eq,←hb]
  exact ⟨q,mem_product.mpr ⟨hl,mem_product.mpr ⟨mem_univ _,hm⟩⟩,by rw [out];exact g⟩

theorem key_load (D : Decode r c) (U V : State r c) (a : Key m) :
    ∑ t : Index r c with tag D t U V a, wt t * Weighted.mult t a.box ≤
      (Fintype.card (State r c):ℝ) * 4 * (flags U V).card := by
  let S := univ.filter (fun t => tag D t U V a)
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨_,d,g,e,_⟩ := (mem_filter.mp hz).2
    have horder := g.order
    rw [e] at horder
    have get (t : Index r c) : ∃ q, t ∈ S → q ∈ codeSpace U V a ∧
        ValidNoLoc (decodeData D U V a q) t := by
      by_cases hm : t ∈ S
      · obtain ⟨q,hq,hu⟩ := extract_code (mem_filter.mp hm).2
        exact ⟨q,fun _ => ⟨hq,hu⟩⟩
      exact ⟨(d.L,d.red,false),fun h => (hm h).elim⟩
    choose q hq using get
    have mem (t) (ht : t ∈ S) := (hq t ht).1
    rw [←sum_fiberwise_of_maps_to (g:=q) mem]
    trans ∑ _ ∈ codeSpace U V a, (2:ℝ)
    · apply sum_le_sum
      intro v _
      apply two_load_neg _ (decodeData D U V a v)
      · intro t ht
        obtain ⟨hm,hv⟩ := mem_filter.mp ht
        rw [←hv]; exact (hq t hm).2
      · intro t ht
        exact (mem_filter.mp (mem_filter.mp ht).1).2.1
    simp only [sum_const,nsmul_eq_mul,codeSpace,card_product,card_univ,Fintype.card_bool]
    push_cast
    have card : ((near r c (a.box.2 2) (a.box.2 0)).card:ℝ) ≤ Fintype.card (State r c) :=
      by exact_mod_cast companion_bound r c horder
    nlinarith only [mul_le_mul_of_nonneg_right card (Nat.cast_nonneg (α:=ℝ) (flags U V).card)]
  change ∑ t ∈ S, wt t * Weighted.mult t a.box ≤ _
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  positivity

end Q8.Rev
