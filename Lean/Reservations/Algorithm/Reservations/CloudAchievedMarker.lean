import Reservations.CloudAchievedReversal
import Reservations.CloudAchievedTimed
import Reservations.CloudAchievedGroups
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each portfolio meeting the size and fit tests yields the advertised
marker cost for any valid choice of its causal parity decisions. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Marker
set_option maxHeartbeats 2600000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ}

structure MarkerInput (W : Realized L T) (pay : Fin L.m → ℝ) where
  path : Fin L.m → Labels (n+1)
  R : Lifted.Portfolio W (nearSites L pay) 0.025 path
  A : Finset (Fin L.m)
  edge : Fin L.m → Label (n+1)
  pick : Lifted.Picked R A edge
  size : (∑ i ∈ nearSites L pay, L.price i) ≤
    ∑ i ∈ A, (Marker.units path (nearSites L pay) i:ℝ) * L.price i
  fit : ∀ i ∈ A, Exclusive path (nearSites L pay) i →
    Discount.Cutoff.Route.Fits L i (Discount.Cutoff.Route.lifted W i 0.025) (path i) (edge i)

theorem near_eligible {i : Fin L.m} (hi : i ∈ nearSites L pay) :
    0 < pay i ∧ ¬Focused L i :=
  (mem_filter.mp (mem_filter.mp hi).1).2

theorem marker_input (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) :
    Nonempty (MarkerInput W pay) := by
  let M := nearSites L pay
  have obs : ∀ i ∈ M, Marker.Lifted.Trace L i 0.025 := fun i hi =>
    Classical.choice (lifted_of_not_distant hc hT full P (near_eligible hi).1 (near_eligible hi).2
      (mem_filter.mp hi).2)
  have off : ∀ i, ∀ hi : i ∈ M, ¬Bypass.Own L i (Discount.Cutoff.Route.splitAt L i 0.025) (L.V i) (obs i hi).Y.A :=
    fun i hi own => (near_eligible hi).2 (focus_of_own hc hT P (near_eligible hi).1
      (mem_insert_of_mem (mem_singleton_self _)) (obs i hi).Y own)
  obtain ⟨path,R,outside⟩ := Lifted.portfolio_outside W hT obs off
  obtain ⟨A,e,p,size,fit⟩ := R.oriented_pick hT full outside
  exact ⟨⟨path,R,A,e,p,size,fit⟩⟩

namespace MarkerInput
variable (M : MarkerInput W pay) (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full)
local notation "B" => M.pick.selection
local notation "F" => Lifted.Switch.reversals (B) full
local notation "cut" => And.right (And.right (M.pick.reversal_spec hT full M.fit))
local notation "V" => Orient.Timed.valid (B) full (F) (cut)

def quote (a : Fin M.A.card → Action) :=
  Orient.Timed.chosenPrice (B) full (F) (cut) a

theorem correct (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (a : Fin M.A.card → Action)
    (dec : ((V).orders a).decisions ((V).family.KC a)) :
    TourAt c (M.quote hT full a) ∧ M.quote hT full a ≤ markerCost W pay := by
  have ok := M.pick.reversal_spec hT full M.fit
  have cost := M.pick.paid_selection hT full hc (fun i hi => P.tight i (near_eligible hi).1)
    (fun _ hi => (near_eligible hi).1.le) M.size (F) ok.2.1
  exact ⟨Orient.Timed.chosen_tour (B) full (F) (cut) hn hc unit a dec,
    Orient.Timed.chosen_price (B) full (F) (cut) ok.1 a cost⟩

end MarkerInput
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.marker_input
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.correct
