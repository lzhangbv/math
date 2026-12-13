import Bourgain.ClassWeight
import Bourgain.CircleIdentities
noncomputable section
open Filter Finset Function Bourgain.Gauss
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Bourgain.Adelic
open Bourgain.Fiber Ultrafield
variable {r : ℕ} {R : Regime r} {u : Ultrafilter (Obs R)} {I : Type}
  {x y : Obs R → QI}
open OAI.NumberTheory.Transcendence.Fields
variable {D : Type} [Fintype D]
variable {g : Generic u} {s : Finset I} {z : I → FieldAt u QI}

theorem Regular.one (g : Generic u) : Regular g 1 := Regular.of_low (one_mem _) one_ne_zero

theorem Regular.neg (ha : Regular g a) : Regular g (-a) := by
  simpa using (Regular.of_low (g := g) (neg_mem (one_mem _)) (neg_ne_zero.mpr one_ne_zero)).mul ha

theorem split_equality {J : Type} [Fintype I] [Fintype J] (w : Weight g)
    (a : I → FieldAt u QI) (b : J → FieldAt u QI)
    (ha : ∀ i, Regular g (a i)) (hb : ∀ j, Regular g (b j))
    (hs : ∑ i, a i = ∑ j, b j) (k : ℚ) :
    (∑ i, if w.val (a i) = k then a i else 0) =
      ∑ j, if w.val (b j) = k then b j else 0 := by
  let Z := Sum.elim a (fun j => -b j)
  have hz (i) (_ : i ∈ univ) : Regular g (Z i) := by
    cases i with
    | inl i => exact ha i
    | inr j => exact (hb j).neg
  have h0 : ∑ i, Z i = 0 := by
    simp [Z,Fintype.sum_sum_type,hs,sum_neg_distrib]
  have hh := split_relation hz h0 (fun i => if w.val (Z i) = k then 1 else 0)
    (fun i hi j hj he => by rw [w.equal _ _ (hz i hi).ne (hz j hj).ne he])
  rw [Fintype.sum_sum_type] at hh
  apply eq_of_add_neg_eq_zero
  rw [← Finset.sum_neg_distrib]
  refine Eq.trans ?_ hh
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    change (if w.val (a i) = k then a i else 0) = (if w.val (a i) = k then 1 else 0) * a i
    split <;> simp
  · refine sum_congr rfl fun j _ => ?_
    change -(if w.val (b j) = k then b j else 0) =
      (if w.val (-b j) = k then 1 else 0) * -b j
    rw [w.neg (hb j).ne]
    split <;> simp

def freeElt (u : Ultrafilter (Obs R)) := cls u Obs.free
def tailElt (u : Ultrafilter (Obs R)) (i : Fin r) := cls u (fun w => w.tail i)

theorem regFree (g : Generic u) : Regular g (freeElt u) :=
  (eligible_free g).regular (mk_ne_zero.mpr (Eventually.of_forall Obs.free_ne))
theorem regTail (g : Generic u) (i : Fin r) : Regular g (tailElt u i) :=
  (eligible_tail g i).regular (mk_ne_zero.mpr (Eventually.of_forall fun w => w.tail_ne i))

theorem generic_circle (u : Ultrafilter (Obs R)) :
    ∑ i, ∑ j, tailElt u i / tailElt u j = 1 + 1 + freeElt u + (freeElt u)⁻¹ := by
  let z (i : Fin r) (w : Obs R) := w.tail i
  have he : (∑ i, ∑ j, z i / z j) = 1 + 1 + Obs.free + (Obs.free (R := R))⁻¹ := by
    funext w
    simp only [Finset.sum_apply,Pi.div_apply,Pi.add_apply,Pi.one_apply,Pi.inv_apply,z]
    exact w.circle
  have hh := congrArg (mk (u := u) (F := fun _ => QI)) he
  simp only [map_sum,mk_div,map_add,map_one,mk_inv] at hh
  exact hh

def score {F : Type} [AddCommMonoid F] [Inv F] [One F] (q : F) (v k : ℚ) :=
  (if (0:ℚ) = k then (1:F) else 0) + (if (0:ℚ) = k then (1:F) else 0) +
    (if v = k then q else 0) + (if -v = k then q⁻¹ else 0)

theorem weighted_circle (w : Weight g) (k : ℚ) :
    corr (tailElt u) (w.val ∘ tailElt u) k = score (freeElt u) (w.val (freeElt u)) k := by
  let q := freeElt u
  have hr := regFree g
  have hr' : Regular g q⁻¹ := by simpa [q] using (Regular.one g).div hr
  have hq : w.val q⁻¹ = -w.val q := by
    simpa [w.one] using w.div one_ne_zero hr.ne
  let b : Fin 4 → FieldAt u QI := ![1,1,q,q⁻¹]
  have hb (i) : Regular g (b i) := by
    fin_cases i
    · exact Regular.one g
    · exact Regular.one g
    · exact hr
    · exact hr'
  let a (p : Fin r × Fin r) := tailElt u p.1 / tailElt u p.2
  have he : ∑ p, a p = ∑ i, b i := by
    rw [Fintype.sum_prod_type]
    simpa [a,b,q,Fin.sum_univ_succ,add_assoc] using generic_circle u
  have hh := split_equality w a b (fun p => (regTail g p.1).div (regTail g p.2)) hb he k
  rw [Fintype.sum_prod_type] at hh
  unfold corr score
  simpa [a,b,Fin.sum_univ_succ,w.one,hq,w.div (regTail g _).ne (regTail g _).ne,
    add_assoc,q] using! hh

theorem actual_score (w : Weight g) (k : ℚ) :
    ∀ᶠ p : Obs R in u, corr p.tail (w.val ∘ tailElt u) k =
      score p.free (w.val (freeElt u)) k := by
  apply (mk_eq_mk (u := u) (F := fun _ => QI)
    (x := fun p => corr p.tail (w.val ∘ tailElt u) k)
    (y := fun p => score p.free (w.val (freeElt u)) k)).mp
  let a := w.val ∘ tailElt u
  let z (i : Fin r) (p : Obs R) := p.tail i
  have he : (fun p : Obs R => corr p.tail a k) = corr (F := Obs R → QI) z a k := by
    funext p
    simp [corr,z,Finset.sum_apply,ite_apply]
  have hf : (fun p : Obs R => score p.free (w.val (freeElt u)) k) =
      score (Obs.free (R := R)) (w.val (freeElt u)) k := by
    funext p
    simp [score,ite_apply]
  rw [he,hf]
  simp only [corr,score,map_add,map_zero,map_one,map_sum,apply_ite (mk (u := u) (F := fun _ => QI)),mk_div,mk_inv]
  exact weighted_circle w k

end Bourgain.Adelic
