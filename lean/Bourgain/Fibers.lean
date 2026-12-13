import Bourgain.Sample

noncomputable section
open Finset
open scoped Classical
namespace Bourgain.Retained
open Pattern
variable {r n : ℕ} {B T : Type} [Fintype B] [Fintype T]
  {a : Circle n → ℝ} {R : Regime r} (S : Retained R a B T)

def primes (e : Coord (r+2)) (w : S.Group) (s : ℕ) (j : Fin r) :=
  let i := rest (order e) j
  S.sets i (S.tag i w) s

theorem primes_ok (e : Coord (r+2)) (w : S.Group) (s : ℕ) (j : Fin r) (p : ℕ)
    (h : p ∈ S.primes e w s j) : Nat.Prime p := S.prime _ _ _ _ h

theorem primes_bound (e : Coord (r+2)) (w : S.Group) (s : ℕ) :
    ∑ j, primeWeight (S.primes e w s j) ≤ R.A s * S.H := by
  obtain ⟨x,rfl⟩ := onto S.t w
  exact (rest_sum (order e) (fun i => primeWeight (S.sets i (S.t i x) s))
    (fun _ => sum_nonneg fun _ _ => log_nat_nonneg _)).trans (S.weight x s)

def pieceAt (e : Coord (r+2)) (w : S.Group) : Slice R T where
  pool := rowPool R n S.hn S.H S.hH (S.primes e w) (S.primes_ok e w) (S.primes_bound e w)
  x t := point (S.X t (first (order e)))
  y t := point (S.X t (second (order e)))
  z t := point ∘ S.X t ∘ rest (order e)

theorem freeze {e : Coord (r+2)} (he : e ∉ high (r+2)) {w v : S.Group}
    (hv : v ∈ Law.atom (data S.tag) (univ.erase e) w) (i : Fin r) :
    S.tag (rest (order e) i) v = S.tag (rest (order e) i) w :=
  fixed S.tag (read_paired S.t S.paired) ((order_ok he).2 i) hv

theorem piece_ok (e : Coord (r+2)) (he : e ∈ univ \ high (r+2)) (w v : S.Group)
    (hv : v ∈ Law.atom (data S.tag) (univ.erase e) w) (x : T) (hx : x ∈ S.cell v) :
    Admissible (S.pieceAt e w).pool ((S.pieceAt e w).x x) ((S.pieceAt e w).y x)
      ((S.pieceAt e w).z x) := by
  let σ := order e
  let u := point ∘ S.X x
  have hr : joinTuple ((S.pieceAt e w).x x) ((S.pieceAt e w).y x)
      ((S.pieceAt e w).z x) = u ∘ σ := recombine σ u
  refine admissible_of_rows R S.hn (show radius (point S.o) = n from S.o.property) S.H S.hH
    (S.primes e w) (S.primes_ok e w) (S.primes_bound e w) _ _ _ ?_ ?_ ?_ ?_ ?_
  · rw [hr]; exact fun i => (S.X x (σ i)).property
  · rw [hr]; exact (S.nd x).permute σ
  · rw [hr]
    obtain ⟨i,j,hij⟩ := S.wide x
    exact ⟨σ.symm i,σ.symm j,by simp only [Function.comp_apply,Equiv.apply_symm_apply]; exact hij⟩
  · rw [hr]; exact fun i => S.bound x (σ i)
  · intro s
    let f (i : Fin (r+2)) := primeWeight (primeSupport (u i) (point S.o) \ S.sets i (S.t i x) s)
    refine le_trans (le_of_eq ?_) ((rest_sum σ f (fun _ => sum_nonneg fun _ _ =>
      log_nat_nonneg _)).trans (S.tail x s))
    refine sum_congr rfl fun i _ => ?_
    unfold f
    rw [S.in_cell hx,show S.tag (rest σ i) v = S.tag (rest σ i) w from
      S.freeze (mem_sdiff.mp he).2 hv i]
    rfl

theorem model (e : Coord (r+2)) (he : e ∈ univ \ high (r+2)) (w : S.Group)
    (J : Finset S.Group) (hJ : J ⊆ Law.atom (data S.tag) (univ.erase e) w) :
    Nonempty (RowModel n (S.pieceAt e w) S.cell S.normalized J) := by
  let σ := order e
  let i := first σ
  let j := second σ
  refine ⟨{
    f := fun v => S.vec (S.tag i v.val)
    g := fun v => S.vec (S.tag j v.val)
    h := fun l => S.vec (S.tag (rest σ l) w)
    nf := fun _ => S.vec_nn _
    ng := fun _ => S.vec_nn _
    nh := fun _ => S.vec_nn _
    uf := fun _ => S.vec_unit _ _
    ug := fun _ => S.vec_unit _ _
    uh := fun _ => S.vec_unit _ _
    disjoint := ?_
    e := fun x => reorder σ (S.X x)
    inj := fun _ _ => ((reorder_inj σ).comp S.inj).injOn
    first := fun _ _ _ _ => rfl
    second := fun _ _ _ _ => rfl
    tail := fun _ _ _ _ => rfl
    majorize := ?_ }⟩
  · intro y v v' h h'
    have hh (z : S.Group) (hz : S.vec (S.tag i z) y ≠ 0) : S.lab y = S.tag i z :=
      by_contra fun h => hz (ite_eq_right h)
    exact Subtype.ext (distinguish S.tag (read_paired _ S.paired) (read_inj _ S.paired)
      (order_ok (mem_sdiff.mp he).2).1 (hJ v.property) (hJ v'.property) ((hh _ h).symm.trans (hh _ h')))
  · intro v x hx
    apply le_of_eq
    rw [normalized,reorder_prod σ,S.in_cell hx,S.in_cell hx]
    refine congrArg (_ * ·) (prod_congr rfl fun l _ => ?_)
    rw [S.in_cell hx,show S.tag (rest σ l) v.val = S.tag (rest σ l) w from
      S.freeze (mem_sdiff.mp he).2 (hJ v.property) l]
    rfl

end Bourgain.Retained
