import CloudWallInterleaved
import CloudJointPricedRank
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Charge a mixed-order switch schedule to its printed repair program -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable
set_option maxHeartbeats 2300000
set_option maxRecDepth 9600
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}
  {q : Reservations.Prices n} {es : Rows} {rows : List Paper.Cable.Source}

namespace MixedSwitches
variable (S : MixedSwitches E)

/-- The predicate describes the actual chosen links. The program is
free to choose any legal switch sequence satisfying the odd tests. -/
structure Printed (c : Vec n) (es : Rows) (rows : List Paper.Cable.Source) where
  F : Fin k → Label n
  K : Fin m → Label n
  R : Fin m → Label n
  legal : seqLegal E S.step F
  swapped : P.swapped K R
  ord : ∀ j, Odd (crossings (P.U j) (seqCur E S.step F k + copies univ K))
  pcs : ∀ i, Odd (crossings (E.U i) (seqCur E S.step F k + copies univ K))
  copiesAt : Copies (seqCur E S.step F k + copies univ K) es
  prepared : Instructions univ (E.ranked.substitute c R) (Sum.elim E.U P.U) E.restoreSet rows

theorem seq_charged {x : Vec n} (hn : 3 ≤ n) (hc : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (w : S.Printed (realCost q) es rows)
    (hjoin : ∀ F, seqLegal E S.step F → ∀ i,
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i))
    (hparts : ∀ F, seqLegal E S.step F → ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ cost d P.full + lpCost (realCost q) x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, (E.benefit x d (S.atTest i) + d (seqOld E S.step w.F i) - d (w.F i)) := by
  rcases w with ⟨F,K,R,legal,hs,hodd,hsw,copiesAt,prepared⟩
  let Q := S.seqShifted legal (hparts F legal)
  let T : Interleaved Q k :=
    { core := seqCur E S.step F k
      edge := E.edge
      U := E.U
      A := E.A
      B := E.B
      S := E.S
      pos := E.pos
      mono := E.mono
      base := rfl
      joined := hjoin F legal
      parts := hparts F legal
      link := E.link
      allow := E.allow }
  have ho : T.OddTests K := ⟨hodd,hsw⟩
  obtain ⟨hw,ht⟩ := T.ranked.charged hn hc hx d hd (K := K) (R := R) hs ho
    (es:=es) (rows:=rows) ⟨copiesAt,prepared⟩
  refine ⟨hw,ht.trans ?_⟩
  have hcost := S.final_cost d legal k le_rfl
  have hfilt : univ.filter (fun i : Fin k => i.val < k) = univ := by
    ext i
    simp
  rw [hfilt] at hcost
  have eQ : cost d Q.full = cost d (seqCur E S.step F k) + cost d (copies univ E.edge) +
      cost d (copies univ P.a) + cost d (copies univ P.b) := by
    change cost d (seqCur E S.step F k + copies univ E.edge + copies univ P.a +
      copies univ P.b) = _
    simp only [cost_add]
  have eP : cost d P.full = cost d E.core + cost d (copies univ E.edge) +
      cost d (copies univ P.a) + cost d (copies univ P.b) := by
    rw [full,E.base]
    simp only [cost_add]
  have eB : (∑ i, T.benefit x d i) = ∑ i, E.benefit x d (S.atTest i) :=
    (Equiv.sum_comp S.atTest (E.benefit x d)).symm
  have eS : (∑ i, both (Q.rate x i) (d (Q.alt i)) (d (Q.a i)) (d (Q.b i))) =
      ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)) := rfl
  have eC : (∑ i, (E.benefit x d (S.atTest i) + d (seqOld E S.step F i) - d (F i))) =
      (∑ i, E.benefit x d (S.atTest i)) + (∑ i, d (seqOld E S.step F i)) - ∑ i, d (F i) := by
    rw [sum_sub_distrib,sum_add_distrib]
  change cost d Q.full + lpCost (realCost q) x / 2 -
      (∑ i, both (Q.rate x i) (d (Q.alt i)) (d (Q.a i)) (d (Q.b i))) -
      (∑ i, T.benefit x d i) ≤ _
  rw [eQ,eB,eS,eC,eP]
  linarith only [hcost]

end MixedSwitches
end Reservations.Incidence.Plan.Interleaved
#print axioms Reservations.Incidence.Plan.Interleaved.MixedSwitches.seq_charged
