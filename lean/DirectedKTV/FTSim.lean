import DirectedKTV.FTRect

/-! Two, three or four local switch schedules. The triangle cases use either
    a nonconstant outside row or column, or an entry crossing the saturated cut. -/
noncomputable section
namespace Q8.Force
open Q8.Repair Q8.Kernel Q8.Moves Q8.Cube Finset
open scoped Classical
variable {n : ℕ} {r c : Margin n} {X Y : State r c} {T : Triple n}

def labels (x y z : Fin n) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) : Triple n :=
  ⟨![x,y,z],by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp [xy,yz,xz,xy.symm,yz.symm,xz.symm] at he ⊢⟩

theorem image3 (T : Triple n) {a b c : Fin 3} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    verts T = {T a,T b,T c} := by
  symm
  apply eq_of_subset_of_card_le
  · simp only [insert_subset_iff,singleton_subset_iff,vertex_mem,and_self]
  · simp [T.injective.eq_iff,ab,bc,ac]

theorem induced_of_triangle (h : Triangle X.val Y.val) :
    ∃ T, Induced X.val T ∧ Y.val = triFlip X.val (verts T) := by
  obtain ⟨x,y,z,a,b,c,d,e,f,g,h,i,j,k,l,he⟩ := h
  have xy : x ≠ y := by rintro rfl; simp [X.property.diag] at a
  have yz : y ≠ z := by rintro rfl; simp [X.property.diag] at b
  have xz : x ≠ z := by rintro rfl; simp [X.property.diag] at c
  let T := labels x y z xy yz xz
  refine ⟨T,⟨true,?_⟩,?_⟩
  · intro u v
    change X.val (![x,y,z] u) (![x,y,z] v) = tri true u v
    fin_cases u <;> fin_cases v <;>
      simp [X.property.diag,a,b,c,d,e,f] <;> rfl
  · rw [image3 T (a:=0) (b:=1) (c:=2) (by decide) (by decide) (by decide)]
    change Y.val = triFlip X.val {x,y,z}
    funext u v
    by_cases cond : (u=x ∨ u=y ∨ u=z) ∧ (v=x ∨ v=y ∨ v=z) ∧ u ≠ v
    · simp only [triFlip,mem_insert,mem_singleton,ite_eq_left cond]
      rcases cond with ⟨rfl|rfl|rfl,rfl|rfl|rfl,ne⟩ <;> first | contradiction | simp_all
    · simp only [triFlip,mem_insert,mem_singleton,ite_eq_right cond]
      exact (he u v cond).symm

theorem orient (X : State r c) {t : Bool} (h : ∀ i j, X.val (T i) (T j) = tri t i j)
    {a b c : Fin 3} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    Oriented X.val (T a) (T b) (T c) (tri t a b) := by
  have eq : ∀ t a b c, a ≠ b → b ≠ c → a ≠ c →
      tri t b c = tri t a b ∧ tri t c a = tri t a b ∧ tri t a c = !(tri t a b) ∧
      tri t b a = !(tri t a b) ∧ tri t c b = !(tri t a b) := by decide
  obtain ⟨e,f,g,i,j⟩ := eq t a b c ab bc ac
  exact ⟨T.injective.ne ab,T.injective.ne bc,T.injective.ne ac,h _ _,
    (h _ _).trans e,(h _ _).trans f,(h _ _).trans g,(h _ _).trans i,(h _ _).trans j⟩

private theorem odd :
    ∀ (d u v w : Bool), ¬(u=v ∧ v=w) →
      ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        ![u,v,w] a = !(tri d a b) ∧ ![u,v,w] b = tri d a b ∧
        ![u,v,w] c = !(tri d a b) := by decide +kernel

theorem three (hi : Induced X.val T) (hy : Y.val = triFlip X.val (verts T))
    (hr : ¬ ConstantRows X.val T) : ∃ x y z i, Link3 X Y x y z i := by
  unfold ConstantRows at hr
  obtain ⟨i,h⟩ := not_forall.mp hr
  obtain ⟨ho,hn⟩ := not_imp.mp h
  let g := ![X.val i (T 0),X.val i (T 1),X.val i (T 2)]
  have eg (u) : g u = X.val i (T u) := by fin_cases u <;> rfl
  have bad : ¬(X.val i (T 0) = X.val i (T 1) ∧ X.val i (T 1) = X.val i (T 2)) := by
    rintro ⟨h0,h1⟩
    apply hn
    intro u v
    fin_cases u <;> fin_cases v <;> simp [h0,h1]
  obtain ⟨t,ht⟩ := hi
  obtain ⟨a,b,c,ab,bc,ac,p,q,s⟩ := odd t _ _ _ bad
  have outside (j) : i ≠ T j := fun e => ho (e.symm ▸ vertex_mem _ _)
  rw [image3 T ab bc ac] at hy
  exact ⟨_,_,_,_,run3 (orient X ht ab bc ac) (outside a) (outside b) (outside c)
    ((eg a).symm.trans p) ((eg b).symm.trans q) ((eg c).symm.trans s) hy⟩

theorem four (hi : Induced X.val T) (hy : Y.val = triFlip X.val (verts T))
    {i j d} (h : Outside X.val T i j d) : ∃ x y z, Link4 X Y x y z i j := by
  obtain ⟨t,ht⟩ := hi
  obtain ⟨ho,ho',ij,e,hr,hc⟩ := h
  have io (a) : i ≠ T a := fun e => ho (e.symm ▸ vertex_mem _ _)
  have jo (a) : j ≠ T a := fun e => ho' (e.symm ▸ vertex_mem _ _)
  have sel : ∀ t d : Bool, ∃ a b c : Fin 3, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ tri t a b = d := by decide
  obtain ⟨a,b,c,ab,bc,ac,rfl⟩ := sel t d
  rw [image3 T ab bc ac] at hy
  exact ⟨_,_,_,run4 (orient X ht ab bc ac) (io a) (io b) (io c) (jo a) (jo b) (jo c)
    ij (hr a) (hr b) (hr c) e (hc a) hy⟩

def Sim (X Y : State r c) :=
  (∃ x y z i, Link3 X Y x y z i) ∨
  (∃ x y z i, Link3 (transpose X) (transpose Y) x y z i) ∨
  (∃ x y z i j, Link4 X Y x y z i j)

theorem simulation (h : ∀ T, ¬Forced r c T) (ht : Triangle X.val Y.val) : Sim X Y := by
  obtain ⟨T,hi,hy⟩ := induced_of_triangle ht
  by_cases hr : ConstantRows X.val T
  · by_cases hc : ConstantCols X.val T
    · right; right
      by_contra hn
      apply h T (isolated_forced X hi hr hc ?_)
      intro i j b hb
      obtain ⟨x,y,z,H⟩ := four hi hy hb
      exact hn ⟨x,y,z,i,j,H⟩
    · right; left
      have hv : Induced (transpose X).val T := by
        obtain ⟨d,hd⟩ := hi
        have eq : ∀ (d : Bool) a b, tri d b a = tri (!d) a b := by decide
        exact ⟨!d,fun i j => (hd j i).trans (eq d i j)⟩
      have he : (transpose Y).val = triFlip (transpose X).val (verts T) := by
        funext i j
        simp only [transpose,hy,triFlip]
        simp only [show (j ∈ verts T ∧ i ∈ verts T ∧ j ≠ i) ↔
          (i ∈ verts T ∧ j ∈ verts T ∧ i ≠ j) by grind]
      exact three hv he hc
  · exact Or.inl (three hi hy hr)

theorem simulate_triangle (h : ∀ T, ¬Forced r c T) (f : State r c → ℝ) (M : ℝ)
    (hm : 0 ≤ M) (hf : ∀ X Y : State r c, Switch X.val Y.val → f X - f Y ≤ M)
    (X Y : State r c) (ht : Triangle X.val Y.val) : f X - f Y ≤ 4 * M := by
  rcases simulation h ht with ⟨_,_,_,_,U,V,a,b,c⟩|⟨_,_,_,_,U,V,a,b,c⟩|⟨_,_,_,_,_,U,V,W,a,b,c,d⟩
  · linarith only [hm,hf _ _ a.sw,hf _ _ b.sw,hf _ _ c.sw]
  · have a' : f X - f (transpose U) ≤ M := hf _ _ a.op.sw
    have b' := hf _ _ b.op.sw
    have c' : f (transpose V) - f Y ≤ M := hf _ _ c.op.sw
    linarith only [hm,a',b',c']
  · linarith only [hf _ _ a.sw,hf _ _ b.sw,hf _ _ c.sw,hf _ _ d.sw]

end Q8.Force
