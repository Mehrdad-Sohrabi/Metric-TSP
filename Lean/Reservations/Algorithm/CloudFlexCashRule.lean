import CloudFlexCashKeep
import CloudJointFacesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Computing a reservation fee

The input uses binary city numbers. For use in the vector-entry
routine, a city's unary index is computed by counting the smaller
cities. This also bounds the output on malformed inputs.
-/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

def cappedIndex (n j : ℕ) := ((List.range n).filter fun i => decide (i < j)).length
def toPosition (n : ℕ) (a : Index) := (cappedIndex n a.1,cappedIndex n a.2)
def testPart (v : Vectors) (r : Cable.Source) (a : Index) : ℚ :=
  if hit r.2.1 a && Pins.unseen r.2.2 a then edgeEntry v.1 v.2.2 a.1 a.2 else 0
def testMass (v : Vectors) (r : Cable.Source) :=
  ((edgePairs v.1).map (testPart v r)).sum
def testFee (z : Tender) (r : Cable.Source) :=
  baseFee z (toPosition z.1.1.1.1.1 r.1) * testMass z.1.1.1.1 r

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {a : Index} {b : Label n} {r : Cable.Source} {u : Rule n}

theorem cappedIndex_val (i : Fin n) : cappedIndex n i.val = i.val := by
  let I := (List.range n).filter fun j => decide (j < i.val)
  have eq : I.toFinset = Finset.range i.val := by
    ext j
    simp only [I,List.mem_toFinset,List.mem_filter,List.mem_range,decide_eq_true_eq,mem_range]
    exact and_iff_right_of_imp fun h => h.trans i.isLt
  rw [cappedIndex,← List.toFinset_card_of_nodup (show I.Nodup from List.nodup_range.filter _),
    eq,card_range]

theorem toPosition_eq (ha : Cable.Names b a) : toPosition n a = a := by
  obtain ⟨i,j,rfl,rfl⟩ := ha
  rw [toPosition,cappedIndex_val,cappedIndex_val]

theorem testMass_eq {cs xs : List ℚ} (hr : Basis.Card u r) :
    testMass (n,cs,xs) r = ∑ e ∈ cutEdges u.shore \ u.menu, Cable.Market.vector n xs e := by
  let f := fun e : Label n =>
    if e ∈ cutEdges u.shore \ u.menu then Cable.Market.vector n xs e else 0
  have sub : cutEdges u.shore \ u.menu ⊆ completeEdges (Fin n) := by
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      have ne : i ≠ j := by
        rintro rfl
        have bad := (mem_sdiff.mp he).1
        simp [mem_cutEdges_pair] at bad
      simpa [completeEdges] using ne
  have rep : (∑ e ∈ cutEdges u.shore \ u.menu, Cable.Market.vector n xs e) =
      ∑ e ∈ completeEdges (Fin n), f e := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  rw [rep,sum_completeEdges_eq_sum_fin_edgePairs n]
  conv_rhs => rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((edgePairs n).map (testPart (n,cs,xs) r)).sum = _
  conv_lhs => rw [←List.map_get_finRange (edgePairs n),List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  let e := (edgePairs n).get j
  have bounds := mem_edgePairs_prod.mp (List.get_mem (edgePairs n) j)
  let i : Fin n := ⟨e.1,bounds.1.trans bounds.2⟩
  let k : Fin n := ⟨e.2,bounds.2⟩
  change testPart (n,cs,xs) r (i.val,k.val) = f s(i,k)
  rw [testPart]
  refine if_congr ?_ rfl rfl
  rw [Bool.and_eq_true,hit_spec hr.2.1 i k,
    Pins.unseen_iff hr.2.2 (show Names s(i,k) (i.val,k.val) from ⟨i,k,rfl,rfl⟩)]
  exact mem_sdiff.symm

theorem testFee_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hr : Basis.Card u r) : (testFee z r : ℝ) = Rule.fee c x u := by
  rw [testFee,Rat.cast_mul,sz,toPosition_eq hr.1,baseFee_eq h sz hr.1,Rule.fee]
  congr 1
  have eq : z.1.1.1.1 = (n,z.1.1.1.1.2.1,z.1.1.1.1.2.2) := Prod.ext sz rfl
  rw [eq,testMass_eq hr,Rat.cast_sum]
  exact sum_congr rfl (fun e _ => by rw [Cable.Market.vector_cast,h.status.solution])

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.testFee_eq

