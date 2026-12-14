import DirectedKTV.Pairing

/-! Recovering two prescribed pairs pays for the choice of their endpoints.
The colors determine their orientation, which need not be fixed in advance. -/
namespace DirectedMix.Pairing
open Fintype
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
variable (D : V → Type) [∀ v, Fintype (D v)] [∀ v, DecidableEq (D v)]
variable {b : ∀ v, D v → Bool}

private def replaceBlue (e : Systems D b) (v : V) (j z : Blue (b v)) :
    Systems D b :=
  Function.update e v ((e v).trans (Equiv.swap j z))

omit [Fintype V] [∀ v, Fintype (D v)] in
private theorem expand_inj {T A : Type} (e : T → Systems D b) (he : Function.Injective e)
    (v : V) (i : Red (b v)) (j : Blue (b v)) (h : ∀ t, e t v i = j)
    (g : A → Blue (b v)) (hg : Function.Injective g) :
    Function.Injective (fun r : T × A => replaceBlue D (e r.1) v j (g r.2)) := by
  rintro ⟨s,a⟩ ⟨t,c⟩ eq
  change replaceBlue D (e s) v j (g a) = replaceBlue D (e t) v j (g c) at eq
  have hv := congrFun eq v
  simp only [replaceBlue, Function.update_self] at hv
  have right := congrArg (fun f : Pair (b v) => f i) hv
  simp only [Equiv.trans_apply,h,Equiv.swap_apply_left] at right
  obtain rfl := hg right
  suffices s=t by rw [this]
  apply he
  funext w
  by_cases hw : w = v
  · subst w
    apply Equiv.ext
    intro k
    exact (Equiv.swap j (g a)).injective (congrArg (fun f : Pair (b v) => f k) hv)
  simpa only [replaceBlue, Function.update_of_ne hw] using congrFun eq w

private theorem one_red {T : Type} [Fintype T] (e : T → Systems D b)
    (he : Function.Injective e) (v : V) (i : Red (b v)) (j : Blue (b v))
    (h : ∀ t, e t v i = j) :
    card T * card (Blue (b v)) ≤ F D := by
  by_cases hT : Nonempty T
  · obtain ⟨t⟩ := hT
    have hl := card_le_of_injective _ (expand_inj D e he v i j h id Function.injective_id)
    rw [card_prod,systems_card D b (e t)] at hl
    exact hl
  have := not_nonempty_iff.mp hT
  simp

private theorem two_red {T : Type} [Fintype T] (e : T → Systems D b)
    (he : Function.Injective e) (v w : V)
    (i : Red (b v)) (j : Blue (b v)) (x : Red (b w)) (y : Blue (b w))
    (h : ∀ t, e t v i = j) (g : ∀ t, e t w x = y)
    (hne : (⟨v,j.val⟩ : Sigma D) ≠ ⟨w,y.val⟩) :
    card T * card (Blue (b v)) * card (Blue (b w)) ≤ 2 * F D := by
  by_cases hw : w = v
  · subst w
    have neq : j ≠ y := fun heq => hne (by rw [heq])
    let A := {z : Blue (b v) // z ≠ y}
    have hsize : card (Blue (b v)) ≤ 2 * card A := by
      have hl : 0 < card A := card_pos_iff.mpr ⟨⟨j,neq⟩⟩
      have hc : card A = card (Blue (b v)) - 1 := by
        simpa only [Fintype.card_subtype_eq] using card_subtype_compl (fun z => z=y)
      omega
    have hp := expand_inj D e he v i j h (fun z : A => z.val) Subtype.val_injective
    have hkeep (a : T × A) : replaceBlue D (e a.1) v j a.2.val v x = y := by
      simp only [replaceBlue, Function.update_self, Equiv.trans_apply, g]
      exact Equiv.swap_apply_of_ne_of_ne neq.symm a.2.property.symm
    have bound := one_red D _ hp v x y hkeep
    rw [card_prod] at bound
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (card T) hsize))
    rw [← Nat.mul_assoc (card T),Nat.mul_comm (card T) 2, Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact Nat.mul_le_mul_left 2 bound
  have hp := expand_inj D e he v i j h id Function.injective_id
  have hkeep (a : T × Blue (b v)) : replaceBlue D (e a.1) v j a.2 w x = y := by
    simp only [replaceBlue, Function.update_of_ne hw, g]
  have bound := one_red D _ hp w x y hkeep
  rw [card_prod] at bound
  omega

private theorem blue_half {I : Type} [Fintype I] (c : I → Bool) (f : Pair c) :
    card (Blue c) = card I / 2 := by
  have h := card_congr (Equiv.sumCompl (fun i => c i = true))
  rw [card_sum] at h
  have eq : card (Red c) = card (Blue c) := card_congr f
  change card (Red c) + card (Blue c) = card I at h
  omega

private theorem orient_pair {I T : Type} {c : I → Bool} (t₀ : T)
    (e : T → Pair c) (i j : I) (h : ∀ t, mate (e t) i = j) :
    ∃ u : Red c, ∃ z : Blue c, (z.val = i ∨ z.val = j) ∧ ∀ t, e t u = z := by
  have opp := mate_opp (e t₀) i
  rw [h] at opp
  by_cases hi : c i = true
  · rw [hi] at opp
    refine ⟨⟨i,hi⟩,⟨j,opp⟩,Or.inr rfl,fun t => Subtype.ext ?_⟩
    simpa only [mate,dite_eq_left hi] using h t
  have hj : c j = true := by cases h' : c i <;> cases h'' : c j <;> simp_all
  refine ⟨⟨j,hj⟩,⟨i,hi⟩,Or.inl rfl,fun t => ?_⟩
  apply (e t).eq_symm_apply.mp
  apply Subtype.ext
  simpa only [mate,dite_eq_right hi] using (h t).symm

theorem two_fixed_bound {T : Type} [Fintype T] (b : ∀ v, D v → Bool)
    (p : T → ∀ v, D v → D v) (hi : ∀ t v, Function.Involutive (p t v))
    (hc : ∀ t v i, b v (p t v i) ≠ b v i) (hd : Function.Injective p)
    (v w : V) (i j : D v) (x y : D w)
    (hij : ∀ t, p t v i = j) (hxy : ∀ t, p t w x = y)
    (hx : (⟨v,i⟩ : Sigma D) ≠ ⟨w,x⟩) (hy : (⟨v,i⟩ : Sigma D) ≠ ⟨w,y⟩) :
    card T * (card (D v)/2) * (card (D w)/2) ≤ 2 * F D := by
  by_cases hT : Nonempty T
  · obtain ⟨t⟩ := hT
    let e : T → Systems D b := fun r u => recode (b u) (p r u) (hi r u) (hc r u)
    have hm (r : T) (u : V) : mate (e r u) = p r u := mate_recode _ _ _ _
    have he : Function.Injective e := by
      intro s r hr
      apply hd
      funext u
      rw [← hm,← hm,hr]
    obtain ⟨a,c,ac,ha⟩ := orient_pair t (fun s => e s v) i j (fun s => by rw [hm,hij])
    obtain ⟨d,f,df,hf⟩ := orient_pair t (fun s => e s w) x y (fun s => by rw [hm,hxy])
    have hcf : (⟨v,c.val⟩ : Sigma D) ≠ ⟨w,f.val⟩ := by
      intro eq
      have eqv := (Sigma.mk.inj eq).1
      subst w
      have eqcf := eq_of_heq (Sigma.mk.inj eq).2
      have hx' : i ≠ x := fun e' => hx (by rw [e'])
      have hy' : i ≠ y := fun e' => hy (by rw [e'])
      rcases ac with ai | aj
      · rcases df with fx | fy
        · exact hx' (ai.symm.trans (eqcf.trans fx))
        · exact hy' (ai.symm.trans (eqcf.trans fy))
      rcases df with fx | fy
      · have h : j = x := aj.symm.trans (eqcf.trans fx)
        exact hy' ((hi t v i).symm.trans (by rw [hij,h,hxy]))
      have h : j = y := aj.symm.trans (eqcf.trans fy)
      exact hx' ((hi t v).injective (by rw [hij,hxy,h]))
    have bound := two_red D e he v w a c d f ha hf hcf
    rw [blue_half _ (e t v),blue_half _ (e t w)] at bound
    exact bound
  have := not_nonempty_iff.mp hT
  simp

end
end DirectedMix.Pairing
