import CloudJointPricedRank
import CloudJointMarkerAnswer
import Reservations.CloudAchievedBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Prices of returned tours for the two commit mechanisms -/
noncomputable section
namespace Reservations.Incidence.Plan.Ranked
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable Attachments Attachments.Connectors
set_option maxHeartbeats 1700000
set_option maxRecDepth 9100

variable {n m k : ℕ} {P : Plan n m} {q : Reservations.Prices n} {x : Vec n}
  {es : Rows} {rows : List Paper.Cable.Source}

def Routed (E : Ranked P k) (d : Vec n) (es : Rows) (rows : List Paper.Cable.Source) : Prop :=
  E.PreparedRepair d (causalPairs E.core P.a P.b P.U) (causalReserved E.core P.a P.b P.U) es rows

theorem ConnectorsR.charged_at {E : Ranked P k} (C : ConnectorsR E)
    (hn : 3 ≤ n) (hq : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (t : Terms k) (lim : ∀ i, C.Limits x d t i)
    (dec : C.decisions (causalPairs E.core P.a P.b P.U)) (prog : E.Routed (realCost q) es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ C.benchmark x d t + lpCost (realCost q) x / 2 - ∑ i, t.gain i := by
  have sw : P.swapped (causalPairs E.core P.a P.b P.U) (causalReserved E.core P.a P.b P.U) :=
    causalPairs_swapped _ _ _ _ (fun i h => P.away i ((show P.a i = P.b i from h) ▸ P.across i))
  have odd : ∀ i, Odd (crossings (P.U i) (E.keep (causalPairs E.core P.a P.b P.U))) :=
    causalPairs_odd _ _ _ _ P.across P.away P.earlier
  obtain ⟨tour,ht⟩ := C.charged hn hq hx d hd sw odd dec prog
  refine ⟨tour,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => C.save hx (lim i)
  rw [sum_add_distrib] at hh
  unfold ConnectorsR.benchmark
  linarith only [hh]

end Reservations.Incidence.Plan.Ranked

namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Paper.Cable
set_option maxHeartbeats 1550000
set_option maxRecDepth 9300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {q : Reservations.Prices (n+1)} {es : Rows} {rows : List Paper.Cable.Source}
  (N : B.Network full h)

theorem replay_run (hT : Bands.Greedy L.priorityKey T) (hn : 2 ≤ n)
    (hq : Reservations.Metric q) (eq : realCost q = c) (unit : lpCost c x = 1)
    (a : Fin B.sites.card → Action)
    (dec : ((N.play hT).certified a).orders.decisions ((N.play hT).certified a).kept)
    (prog : ((N.play hT).certified a).tests.Routed c es rows) :
    ∃ ht : MetricTSP.IsTour (n+1) (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ N.replayPrice hT a := by
  have cast {m k : ℕ} {P : Plan (n+1) m} {E : Ranked P k}
      (h : E.Routed c es rows) : E.Routed (realCost q) es rows := by rw [eq];exact h
  have hd (e) : realCost q e ≤ Windows.clipped d e := by
    rw [eq]
    exact d.adjusted_ge _
  have bound := ((N.play hT).certified a).orders.charged_at (by omega) hq hx
    (Windows.clipped d) hd (B.rates full (N.side (B.active a)) h)
    ((N.play hT).limits a h N.hh _ (N.agree a)) dec (cast prog)
  rw [eq,unit] at bound
  exact bound
end Reservations.Assembly.Discount.Cutoff.Batch.Network

namespace Reservations.Manuscript.Sparse.Shore.MarkerInput
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Marker Paper.Cable
set_option maxHeartbeats 1500000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ}
  (M : MarkerInput W pay) (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full) {b : MarkerPass.Program}
  {q : Reservations.Prices (n+1)} {es : Rows} {rows : List Paper.Cable.Source}

local notation "B" => M.pick.selection
local notation "F" => Lifted.Switch.reversals (B) full
local notation "cut" => And.right (And.right (M.pick.reversal_spec hT full M.fit))
local notation "V" => Orient.Timed.valid (B) full (F) (cut)
local notation "action" => Paper.Cable.read M.A.card (Prod.fst (MarkerPass.run b))

theorem marker_run (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (hq : Reservations.Metric q) (eq : realCost q = c)
    (P : Reservations.Manuscript.Sparse.Prices W pay)
    (ok : MarkerPass.Inputs (Orient.layout (B) full (F)) b)
    (prog : ((V).tests action).Routed c es rows) :
    ∃ ht : MetricTSP.IsTour (n+1) (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ markerCost W pay := by
  obtain ⟨_,_,dec,_,price⟩ := M.machine hT full hc hn unit P ok
  have cast {m k : ℕ} {P : Plan (n+1) m} {E : Ranked P k}
      (h : E.Routed c es rows) : E.Routed (realCost q) es rows := by rw [eq];exact h
  have hd (e) : realCost q e ≤ Windows.clipped d e := by
    rw [eq]
    exact d.adjusted_ge _
  have bound := ((V).orders action).charged_at (by omega) hq hx (Windows.clipped d) hd
    (Orient.rates (B) full (F))
    (Orient.Timed.limits (B) full (F) (cut) (fun _ _ h => (cut).allowed_on h) action) dec (cast prog)
  rw [eq,unit] at bound
  obtain ⟨tour,paid⟩ := bound
  exact ⟨tour,paid.trans price⟩

end Reservations.Manuscript.Sparse.Shore.MarkerInput
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.replay_run
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.marker_run
