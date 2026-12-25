import CloudCoverCompressionSize
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A polynomial bit bound is added per elimination. In particular
the input magnitude appears only once, even across repeated uses
of the compressor by the outer scan. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

variable {d : Direction} {n p M : ℕ} {L : Table}

def MatrixBound (d : Direction) (P : ℕ → ℕ) :=
  ∀ p n L, valid n L = true → n + L.length ≤ p →
    (linksCode (d n (L.map Prod.snd))).length + 1 ≤ P p

def Bounded (L : Table) (m : ℕ) := ∀ x ∈ L, (encNat x.1.2).length ≤ m

theorem step_growth {P : ℕ → ℕ} (hd : DirectionExact d) (hP : MatrixBound d P)
    (hp : n + L.length ≤ p) (hM : Bounded L M) :
    Bounded (step d n L) (M + (P p + 1)) := by
  intro y hy
  unfold step at hy
  split at hy
  next hv =>
    split at hy
    next hs =>
      have ok : ∀ t ∈ L.map Prod.snd, t.length = n := by
        intro t ht
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact (valid_iff _ _).mp hv x hx
      let q : Pivot := (L,d n (L.map Prod.snd))
      have ex := (hd.valid n _ (by simpa using hs) ok).2.1
      rw [List.length_map] at ex
      have hq : Proper q := proper q ex
      obtain ⟨i,hi,rfl⟩ := member hy
      rw [← Nat.add_assoc]
      exact revised_size hi hq.inside hM (hP _ _ _ hv hp)
    exact (hM y hy).trans (Nat.le_add_right _ _)
  exact (List.not_mem_nil hy).elim

theorem trace_growth {P : ℕ → ℕ} (hd : DirectionExact d) (hP : MatrixBound d P)
    (hp : n + L.length ≤ p) (hM : Bounded L M) (k : ℕ) :
    Bounded ((step d n)^[k] L) (M + k*(P p+1)) := by
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    rw [Function.iterate_succ_apply',Nat.succ_mul,←Nat.add_assoc]
    exact step_growth hd hP ((Nat.add_le_add_left (trace_length k) n).trans hp) ih

theorem compress_growth (hd : DirectionExact d) (ht : DirectionPoly d) :
    CompressionGrowth (compress d) := by
  obtain ⟨P,hpoly,hP⟩ := direction_bound ht
  refine ⟨fun x => x*(P x+1),PolyBounded.self.mul (hpoly.add (.const 1)),?_⟩
  intro n M L hM y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have bound := trace_growth hd hP (p:=n+L.length) le_rfl hM L.length x hx
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) M)

end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.compress_growth
