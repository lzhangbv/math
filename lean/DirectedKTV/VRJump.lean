import DirectedKTV.VRFlip
import DirectedKTV.VLMake

/-! Both directions of both grid steps, including decreasing indices. -/
noncomputable section
namespace Q8.Rev
open Repair Kernel Intervals Grid Assemble Sharp
variable {m : ℕ} {r c : Margin m} {A B X Y : Table m} {s x y : Fin m}
  {d : Arc m} {i j : ℕ} {w : Corner} {u : Bool}

structure Jump (A B : Table m) (s x y : Fin m) (u : Bool) : Prop where
  eq : B = flipRow s x y A
  one : A s x = u
  two : A s y = !u
  sx : s ≠ x
  sy : s ≠ y

theorem flip_swap (s x y : Fin m) (A : Table m) : flipRow s y x A = flipRow s x y A := by
  funext p q; simp only [flipRow,or_comm (a:=q = y)]
theorem Jump.swap (h : Jump A B s x y u) : Jump A B s y x (!u) :=
  ⟨h.eq.trans (flip_swap _ _ _ _).symm,h.two,by simpa using h.one,h.sy,h.sx⟩
theorem Jump.rev (h : Jump A B s x y u) : Jump B A s y x u := by
  refine ⟨?_,?_,?_,h.sy,h.sx⟩
  · rw [h.eq,flip_swap s x y,unflip]
  · simp [h.eq,flipRow,h.two]
  simp [h.eq,flipRow,h.one]

theorem valid_jump {t : Intervals.Step m} (hd : ∀ i, X i i = false) (hy : ∀ i, Y i i = false)
    (h : Intervals.Valid X Y A t) (e : B=t.run A) : Jump A B t.t t.src t.dst true := by
  refine ⟨e.trans (move_equal h.ne ⟨h.off,h.old,h.new⟩),h.old,h.new,?_,h.off⟩
  intro eq
  exact h.diff₁ (by rw [←eq,hd,hy])

theorem jumpH (hd : ∀ i, X i i = false) (hy : ∀ i, Y i i = false)
    (st : Circuit X Y A d.p d.q d.S d.T) (pl : Place d i j w) :
    Jump (d.grid A w) (d.grid A (other i w.1,w.2))
      (d.u i) (d.a w.1) (d.a (other i w.1)) true := by
  obtain ⟨e,v⟩ := st.horizontal i w.2 pl.hi pl.inside.2
  have p : Jump (d.grid A (i,w.2)) (d.grid A (i+1,w.2))
      (d.u i) (d.a i) (d.a (i+1)) true := valid_jump hd hy v e
  obtain ⟨x,y⟩ := w
  rcases (show x=i ∨ x=i+1 from pl.xy.1) with rfl|rfl
  · simpa [other] using p
  simpa [other] using p.rev

theorem jumpV (hd : ∀ i, X i i = false) (hy : ∀ i, Y i i = false)
    (st : Circuit X Y A d.p d.q d.S d.T) (pl : Place d i j w) :
    Jump (d.grid A w) (d.grid A (w.1,other j w.2))
      (d.v j) (d.b w.2) (d.b (other j w.2)) false := by
  obtain ⟨e,v⟩ := st.vertical w.1 j pl.inside.1 pl.hj
  have p : Jump (d.grid A (w.1,j)) (d.grid A (w.1,j+1))
      (d.v j) (d.b j) (d.b (j+1)) false := (valid_jump hd hy v e).swap
  obtain ⟨x,y⟩ := w
  rcases (show y=j ∨ y=j+1 from pl.xy.2) with rfl|rfl
  · simpa [other] using p
  simpa [other] using p.rev

theorem other_in (h : i<j) {k} (_p : k=i ∨ k=i+1) : other i k ≤ j := by
  unfold other; split <;> omega
theorem other_opp {k} (_p : k=i ∨ k=i+1) : other i k=i ∨ other i k=i+1 := by
  unfold other; split <;> omega
theorem other_back {k} (p : k=i ∨ k=i+1) : other i (other i k)=k := by
  unfold other; split_ifs <;> omega
theorem sideH (pl : Place d i j w) : Place d i j (other i w.1,w.2) :=
  ⟨pl.hi,pl.hj,other_opp pl.xy.1,pl.xy.2⟩
theorem sideV (pl : Place d i j w) : Place d i j (w.1,other j w.2) :=
  ⟨pl.hi,pl.hj,pl.xy.1,other_opp pl.xy.2⟩

end Q8.Rev
