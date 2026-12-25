import Reservations.CloudWallBatchBenchmark
import Reservations.CloudJointRegular
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A certified batch finances its full sum of connector gains in the
same tour and secondary budget, for any compatible loss orientation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Flexible
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Reservations.Manuscript.Sparse.Shore
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) (a : Fin B.sites.card → Action)
local notation "C" => V.certified a
local notation "κ" => Windows.clipped d
local notation "A" => B.active a
local notation "Q" => V.omitted a

theorem financed (h : ℝ) (hh : h ∈ Set.Ioc (0:ℝ) 0.07204)
    (F : Finset (Fin L.m)) (agrees : ∀ i ∈ A, i ∈ F ↔ i ∈ V.flip a)
    (hT : Bands.Greedy L.priorityKey T) (hc : IsMetric c) (hn : 2 ≤ n)
    (unit : lpCost c x = 1) (valid : L.CablesValid A ext) (sub : Q ⊆ W.baseTree)
    (paid : (∑ i ∈ A, L.adjustedUnit i * (1 + h)) ≤
      (∑ e ∈ Q, κ e) + ∑ i, 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ))
    (dec : (C).orders.decisions (C).kept) :
    (∑ l, (B.rates full F h).gain l) ≤ connectorRoom W := by
  have tour := tourOpt_le hc ((C).tour (d:=κ) (by omega) hc hx unit (fun e => d.adjusted_ge (c e))
    (B.rates full F h) (V.limits a h hh F agrees) dec)
  unfold connectorRoom
  linarith only [tour,V.benchmark a h F hT hc valid sub paid]

end Reservations.Assembly.Discount.Cutoff.Batch.Flexible
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.financed
