import CloudWallDynamic
import CloudJointReplay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The causal replay is the unique descending choice on each current core.
Consequently the per-piece parity checks survive every later exchange. -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable
set_option maxHeartbeats 1850000
set_option maxRecDepth 10500
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

def descendingChoice (P : Plan n m) (G : RecursiveTSP.Pricing.Edges n) : Mixed.Choices P G where
  keep := causalPairs G P.a P.b P.U
  spare := causalReserved G P.a P.b P.U
  swap := causalPairs_swapped G P.a P.b P.U (fun i eq => P.away i (eq ▸ P.across i))
  odd := causalPairs_odd G P.a P.b P.U P.across P.away P.earlier

theorem replay_eq_ordinary (P : Plan n m) (G : RecursiveTSP.Pricing.Edges n) :
    (Mixed.ordinary P G).keep = causalPairs G P.a P.b P.U :=
  funext fun i => Mixed.unique_suffix (Mixed.ordinary P G) (descendingChoice P G)
    0 (fun _ _ => rfl) i (Nat.zero_le _)

def evaluate (D : MultilevelSchedule E) (M : RecursiveTSP.Pricing.Edges n) (i : Fin k) (t : MultilevelSchedule.Triple n) :=
  if Even (crossings (E.U (D.atTest i))
    (M.erase t.1 + copies univ (causalPairs M P.a P.b P.U))) then t.2.1 else t.2.2

theorem evaluate_spec {D : MultilevelSchedule E} {i : Fin k} {M : RecursiveTSP.Pricing.Edges n}
    {cur rest : Rows} {t : MultilevelSchedule.Triple n} {p : Fin m → PairRow} {pairs : List PairRow} {U : City}
    {near far : Paper.Flex.Index}
    (code : Copies M cur) (row : ValidRows P.a P.b P.U p)
    (rs : pairs = (descending m m).map p) (side : Side (E.U (D.atTest i)) U)
    (del : Copies (M.erase t.1) rest) (hn : Names t.2.1 near) (hf : Names t.2.2 far) :
    Copies (evaluate D M i t ::ₘ M.erase t.1)
      ((if odd U (rest ++ replay (cur,pairs)) then far else near) :: rest) := by
  have rep := replay_spec (D:=(cur,pairs)) code row rs
  have q := (del.append rep).odd_iff side
  rw [←Nat.not_even_iff_odd] at q
  apply Copies.add _ del
  rw [evaluate]
  split
  · rename_i h
    rw [ite_eq_right (fun yes => (q.mp yes) h)]
    exact hn
  rename_i h
  rw [ite_eq_left (q.mpr h)]
  exact hf

namespace MixedOrder
variable (S : MixedOrder E)

theorem odd_after_picks {F : Fin k → Label n}
    (pick : ∀ i, F i = S.pick (seqCur E S.step F i.val) i) :
    seqLegal E S.step F ∧
      ∀ i, Odd (crossings (E.U i) (seqCur E S.step F k +
        copies univ (causalPairs (seqCur E S.step F k) P.a P.b P.U))) := by
  have legal : seqLegal E S.step F := by
    intro i
    have hi := pick i
    unfold MixedOrder.pick at hi
    split at hi
    · exact .inl hi
    · exact .inr hi
  let C := descendingChoice P (seqCur E S.step F k)
  refine ⟨legal,?_⟩
  intro u
  obtain ⟨i,rfl⟩ := S.atTest.surjective u
  let M := seqCur E S.step F i.val
  have same : ∀ j : Fin m, S.remaining i ≤ j.val →
      crossings (P.U j) (seqCur E S.step F k) = crossings (P.U j) M := by
    intro j hj
    exact S.stable_after legal _ i.val (fun v hv => S.before F i v hv j hj) k i.isLt.le le_rfl
  have eq := Mixed.cross_suffix C (Mixed.ordinary P M) (S.remaining i) same
    (E.U (S.atTest i)) (S.after i)
  have stable := S.stable_after legal (E.U (S.atTest i)) (i.val+1)
    (fun j hj => S.later F i j hj) k i.isLt le_rfl
  change Odd (crossings (E.U (S.atTest i)) (seqCur E S.step F k + copies univ C.keep))
  rw [crossings_add,stable,eq,← crossings_add,seqCur_succ,Multiset.cons_add,crossings_cons']
  have hp := pick i
  unfold MixedOrder.pick at hp
  change F i = if Even (crossings (E.U (S.atTest i))
      (M.erase (seqOld E S.step F i) + copies univ (Mixed.ordinary P M).keep))
    then seqNear E S.step F i else seqFar E S.step F i at hp
  rw [hp]
  split
  · rename_i even
    rw [ite_eq_left (S.first F i)]
    rcases even with ⟨r,hr⟩
    exact ⟨r,by unfold M at hr ⊢; rw [hr]; omega⟩
  · rename_i odd
    rw [ite_eq_right (S.second F i),zero_add]
    exact Nat.not_even_iff_odd.mp odd
end MixedOrder
end Reservations.Incidence.Plan.Interleaved
#print axioms Reservations.Incidence.Plan.Interleaved.evaluate_spec
#print axioms Reservations.Incidence.Plan.Interleaved.MixedOrder.odd_after_picks
