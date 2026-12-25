import CloudCoverCanonicalOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Number the extra chords first. Number the partners by the
size of their forward reach set, breaking ties by input position. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

variable [Fintype I] {m k : ℕ}

def code (A : Physical G E) (f : Physical.Sides (n:=n) (I:=I))
    (a : I ≃ Fin m) (b : {e : E // e ≠ A.root} ≃ Fin k) : A.Chord → ℕ :=
  Sum.elim (fun i => k + reachCount A f i * m + (a i).val) (fun e => (b e).val)

theorem order {A : Physical G E} (a : I ≃ Fin m)
    (b : {e : E // e ≠ A.root} ≃ Fin k)
    (cut : A.Elementary f) (hs : Spans G Set.univ) :
    CycleTree.Order A.basis f (code A f a b) := by
  have cmp {i j : I} (lt : reachCount A f i < reachCount A f j) :
      code A f a b (.inl i) < code A f a b (.inl j) := by
    have h := Nat.mul_le_mul_right m (show reachCount A f i + 1 ≤ reachCount A f j from lt)
    rw [Nat.succ_mul] at h
    simp only [code,Sum.elim_inl]
    have := (a i).isLt
    omega
  refine ⟨?_,fun _ _ h => Sum.inl.inj h,?_,?_⟩
  · rintro (i|e) (j|d) he
    · rcases lt_trichotomy (reachCount A f i) (reachCount A f j) with h|h|h
      · exact ((cmp h).ne he).elim
      · simp only [code,Sum.elim_inl,h,Nat.add_left_cancel_iff] at he
        exact congrArg Sum.inl (a.injective (Fin.ext he))
      exact ((cmp h).ne he.symm).elim
    · simp only [code,Sum.elim_inl,Sum.elim_inr] at he
      have := (b d).isLt
      omega
    · simp only [code,Sum.elim_inl,Sum.elim_inr] at he
      have := (b e).isLt
      omega
    exact congrArg Sum.inr (b.injective (Fin.ext he))
  · intro i
    exact (Parity.binary _).resolve_left (A.pair_crosses hs cut i)
  intro i j lt
  cases j with
  | inl j =>
    have ne : i ≠ j := by
      intro eq
      subst j
      exact (lt_irrefl _ lt)
    by_contra nz
    exact (cmp (reach_lt cut hs (show Follow A f i j from ⟨ne,nz⟩))).not_ge lt.le
  | inr e =>
    change k + reachCount A f i * m + (a i).val < (b e).val at lt
    have := (b e).isLt
    omega

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.order
