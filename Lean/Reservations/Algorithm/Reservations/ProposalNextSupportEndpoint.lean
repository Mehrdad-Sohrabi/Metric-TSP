import Reservations.ProposalNextFunding
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 380000
set_option maxRecDepth 10800

theorem joint_of_support (pay : SupportConstruction) : JointConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar
  let B := supplement L rx
  have validB : B.Valid H := supplement_valid H hq hw
  refine ⟨B,validB,0,le_rfl,placement_zero H hfar hdir hl hw B validB,?_⟩
  intro C E hadd hpair reversed directions _low
  have hP :=
    pay hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good hpos full test middle direct
      fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay w hw ws far H hfar
      C E hadd hpair reversed directions
  have valid := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have hr : rateAllowed (L:=L) (revisedRate L rx) := fun i {U} _ => revised_range L rx i U
  have eq := Initial.Access.joint_support_eq hc hx C ht (extraEnabled L (B.en rx))
    (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) valid (rate_allowed _ hr)
  refine ⟨0,?_,?_⟩
  · intro panel mixed
    simpa only [zero_div,add_zero] using Initial.mixed_exterior_exact L hn hc unit panel mixed
  rw [add_zero]
  have bound := Initial.Access.gross_final_revised_bound rx hc hx C ht H E W hT hfar full
    hp hq hdir hl hw ws hpos valid
  exact Or.inl (smaller_ledger W bound (remaining_ledger W rx H far full hc hT eq hP))

theorem support_integrality_ratio (law : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (path : PathEstimates) (projection : SignedConstruction)
    (contacts : SupportConstruction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  joint_heads_integrality_ratio law mixed ⟨path,projection,joint_of_support contacts⟩
end Reservations.Manuscript
#print axioms Reservations.Manuscript.joint_of_support
#print axioms Reservations.Manuscript.support_integrality_ratio
