import CloudJointSheetsInput
import CloudJointPruneSpec
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Building the marker rows from the same site table and one edge list -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex
set_option maxHeartbeats 1480000
set_option maxRecDepth 10600

def event (s : KitData) (labels : Rows) (a : Sheet) (j : ℕ) : MarkerBuild.Event :=
  (port s.1 a j,labels.getD a.1.1.1.1 default,clock s.2.2.2 (a.1,[]))

def buildMarker (p : Layout × Rows) : MarkerBuild.Setup :=
  let s := initial p.1
  let rows := indexed (event s p.2) (active p.1)
  let old := past s.2.2
  ((s.1,MarkerBuild.base s.2.1 old rows,old,rows),marker s.2.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {B : Selection W} {b : Layout} {labels : Rows}

def Displacements (B : Selection W) (labels : Rows) : Prop :=
  ∀ i ∈ B.sites, Names (B.edge i) (labels.getD i.val default)

theorem Recorded.marked {B : Selection W} (ok : Recorded W code B.sites b)
    (edges : Displacements B labels) :
    ∃ p old r, MarkerBuild.RowsAt B code (buildMarker (b,labels)) p old r := by
  let s := initial b
  have recs := ok.initial_spec
  obtain ⟨old,h,level,mates,links⟩ := recs.rows.past
  obtain ⟨a,eq,data⟩ := ok.active_spec (B:=MarkerBuild.group B)
  let p : Fin B.sites.card → MarkerBuild.Event :=
    fun j => event s labels (a j) j.val
  have ev : indexed (event s labels) (active b) = (List.finRange B.sites.card).map p := by
    rw [eq,indexed_eq];rfl
  have removed (j) : Names (B.displaced j) (p j).2.1 := by
    change Names (B.displaced j) (labels.getD (a j).1.1.1.1 default)
    rw [(data j).1.rank]
    exact edges _ (B.mem j)
  let ctx := (buildMarker (b,labels)).1
  have valid : MarkerBuild.Input B code ctx p old := by
    refine ⟨recs.count,recs.cost,MarkerBuild.base_spec recs.tree ev removed h mates links,ev,?_,
      removed,?_,h,level,mates,links⟩
    · exact fun j => port_spec recs (data j)
    intro j
    exact recs.rows.clock (l:=((a j).1,[])) (data j).1
  exact ⟨p,old,recs.rows.mark B valid⟩

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Recorded.marked
