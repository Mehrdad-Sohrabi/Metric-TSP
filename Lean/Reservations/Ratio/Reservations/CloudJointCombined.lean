import Reservations.CloudJointClose
import Reservations.CloudJointGrouping
import Reservations.CloudJointConnector

noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 3500000
set_option maxRecDepth 11500

open Sparse.Shore
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection


set_option maxHeartbeats 16000000 in
theorem connector_estimate : ConnectorEstimate := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp hpool sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar B C E hadd hpair rev dirs due mass rates pole low pr net
  exact regroup hc hT hn unit full pr (bridge_payment hc hT full hn unit pr)
    (closed_payment hc hT full hn unit pr)

theorem joint_contacts : JointConstructionPool :=
  joint_of_terminal (terminal_of_connectors connector_estimate)

theorem joint_settlement : JointSettlementPool := ⟨section_six, signed, joint_contacts⟩

theorem ratio_of_checked_grids (plain : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) :
    Statement.Ratio Set.univ < 1499899562692 / 1000000000000 :=
  joint_heads_pool_integrality_ratio plain mixed joint_settlement

end Reservations.Manuscript
#print axioms Reservations.Manuscript.connector_estimate
#print axioms Reservations.Manuscript.joint_settlement
#print axioms Reservations.Manuscript.ratio_of_checked_grids
