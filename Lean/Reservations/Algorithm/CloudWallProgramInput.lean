import CloudWallPortfolio
import CloudJointSheetsTable
import CloudFlexStaticOrdered
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Specialization to the ordered reservation program -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows Manuscript.Sparse.Shore
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1850000
set_option maxRecDepth 10900

def prepare (a : OldRows.Program) : Portfolio :=
  ((a.1.1,mirror a.1.2),sequence a.2,arranged a.2)

def quoted (a : OldRows.Program) := prices (prepare a)
def funded (a : OldRows.Program) := positiveIds (prepare a)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {a : OldRows.Program} (ok : Good W a) (own : FirstOwner L)
include ok own

theorem prepare_spec : Ready W (OldRows.code L) (prepare a) := by
  refine ⟨ok.count,ok.cost,ok.mass,?_,ok.table.listing,⟨ok.table.arranged⟩,own⟩
  change Records T (mirror a.1.2)
  simpa using ok.tree.mirror

theorem quoted_spec (i : Fin L.m) : ((quoted a).getD i.val 0:ℝ) = capDue W i :=
  (prepare_spec ok own).prices_spec i

theorem quoted_eq :
    (quoted a).map (fun z : ℚ => (z:ℝ)) = (List.finRange L.m).map (capDue W) := by
  have h := prepare_spec ok own
  obtain ⟨b,hb,v⟩ := h.listing.listing
  change List.map (fun z : ℚ => (z:ℝ)) ((prepare a).2.1.map (amountAt (prepare a))) = _
  rw [hb,List.map_map,List.map_map]
  exact List.map_congr_left (fun j _ => h.amount (v j))

theorem funded_spec (i : Fin L.m) : i.val ∈ funded a ↔ 0 < capDue W i :=
  (prepare_spec ok own).positive_iff
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.quoted_spec
#print axioms Reservations.Paper.Due.funded_spec
