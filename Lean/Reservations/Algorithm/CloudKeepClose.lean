import CloudKeepAssemblyFinal
import CloudKeepOffer
import CloudKeepPortfolio
import CloudCoverPreferred
import CloudFlexCanonical
import CloudKeepGuided
import Reservations.CloudProvider

/-! # Combining the six parts of the common tour comparison -/
noncomputable section
namespace Reservations.Paper.Spread
open MetricTSP ShiftMachine Laminar Finset Bands.Schedules Assembly
open DirectedLP Keep.Checked
set_option maxHeartbeats 5500000
set_option maxRecDepth 15500
set_option quotPrecheck false
set_option Elab.async false
attribute [local irreducible] constructForest batch wirePlan

theorem portfolio_excludes {select : SpokeProgram} {sign : Signer}
    (plain : Reservations.Exterior.PanelChart.Endpoints)
    (mixed : Reservations.Exterior.MixedChart.Endpoints)
    (works : ∀ [p : Provider], ConstructsSpokes select) (correct : SignGuarantee sign) :
    ExcludesFloor (portfolio (forSpokes select) sign) := by
  intro provider n hn d hd a len hx pos
  dsimp only
  intro stage cheap z hz scale norm hc unit K opt hK ok v full tight rc rx T W replay
    hfull trials greedy score room floor
  unfold portfolio at floor
  obtain ⟨A⟩ := pathCandidates_spec hc v rx hn rfl norm replay full hK unit tight floor.left
  have same := congrArg Execution.schedule replay.symm
  have connect := Cable.comparisons_all hc norm rfl v replay greedy hfull hn unit floor.right.left
  have spoke := (@works provider).paid hc rx norm rfl v replay hn unit hK hfull greedy trials
    floor.right.right.right.right.left
  have measured := A.measured (hs:=ok.1) v hn norm replay unit floor.right.right.right.left
  have purchased := A.purchases (hs:=ok.1) v hn len norm same unit opt correct
    floor.right.right.right.right.right (Flex.firstMinimum _) (Flex.canonical_first _)
    (Flex.guided _ rfl)
  exact A.contradiction (hs:=ok.1) v hn norm replay unit greedy hfull trials score room
    plain mixed floor.right.right.left connect spoke measured purchased

end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.portfolio_excludes
