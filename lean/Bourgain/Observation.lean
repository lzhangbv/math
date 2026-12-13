import Bourgain.GaussianField
import Bourgain.RowModel
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
noncomputable section
open Finset Filter Bourgain.Gauss
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry
open scoped Classical
namespace Bourgain

variable {r : ℕ} {R : Regime r}

structure Obs (R : Regime r) where
  P : Pool R
  x : Freq
  y : Freq
  z : Fin r → Freq
  valid : Admissible P x y z

namespace Obs
variable (w : Obs R)

def entry := joinTuple w.x w.y w.z

theorem hx : radius w.x = w.P.n := by simpa [joinTuple] using w.valid.1 0
theorem hy : radius w.y = w.P.n := by simpa [joinTuple] using w.valid.1 (Fin.succ 0)
theorem hz (j : Fin r) : radius (w.z j) = w.P.n := by
  simpa [joinTuple] using w.valid.1 j.succ.succ

theorem pair_ne : w.x + w.y ≠ 0 := by
  let j : Fin (r+2) := Fin.succ 0
  have hj : 0 ≠ j := (Fin.succ_ne_zero _).symm
  have h : ({0,j} : Finset (Fin (r+2))) ≠ univ := by
    intro he
    have hc := congrArg Finset.card he
    rw [card_pair hj,card_univ,Fintype.card_fin] at hc
    have := R.many
    omega
  have hh := w.valid.2.1.2 {0,j} (by simp) h
  rw [sum_pair hj] at hh
  simpa [joinTuple,j] using hh

def free : QI := coord w.x / coord w.y
def tail (j : Fin r) : QI := coord (w.z j) / coord (w.z ⟨0,by have := R.many;omega⟩)
def primes := univ.biUnion (fun i =>
  primeSupport (w.z i) (w.z ⟨0,by have := R.many;omega⟩))

theorem height_le (i j : Fin (r+2)) :
    height (coord (w.entry i) / coord (w.entry j)) ≤ R.C * w.P.H := by
  unfold entry
  rw [height_coord w.P.hn (w.valid.1 i) (w.valid.1 j)]
  exact w.valid.2.2.2.1 i j

theorem free_bound : height w.free ≤ R.C * w.P.H := by
  simpa [free,entry,joinTuple] using w.height_le 0 (Fin.succ 0)

theorem tail_bound (j : Fin r) : height (w.tail j) ≤ R.C * w.P.H := by
  unfold tail
  rw [height_coord w.P.hn (w.hz _) (w.hz _)]
  simpa [joinTuple] using w.valid.2.2.2.1 j.succ.succ
    (⟨0,by have := R.many;omega⟩ : Fin r).succ.succ

theorem primes_prime : ∀ p ∈ w.primes, Nat.Prime p := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (Nat.mem_primeFactors.mp hi).1

theorem primes_cost (s : ℕ) :
    primeWeight (w.primes \ w.P.S s) ≤ R.η s * w.P.H := w.valid.2.2.2.2 s

theorem unit_free : Adelic.UnitOff w.primes w.free := by
  let a : Circle w.P.n := ⟨w.x,w.hx⟩
  let b : Circle w.P.n := ⟨w.y,w.hy⟩
  let c : Fin r → Circle w.P.n := fun i => ⟨w.z i,w.hz i⟩
  have hs : primeSupport w.x w.y ⊆ w.primes :=
    two_free_support w.P.hn a b c ⟨0,by have := R.many; omega⟩ w.valid.sum
  exact fun v p hv hp => unit_off inc w.P.hn a b v p hv (fun h => hp (hs h))

theorem unit_tail (j : Fin r) : Adelic.UnitOff w.primes (w.tail j) := by
  intro v p hv hp
  exact unit_off inc w.P.hn ⟨_,w.hz j⟩ ⟨_,w.hz ⟨0,by have := R.many;omega⟩⟩ v p hv
    (fun h => hp (mem_biUnion.mpr ⟨j,mem_univ _,h⟩))

end Obs
end Bourgain
