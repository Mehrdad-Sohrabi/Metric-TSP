import Reservations.CloudJointScheduledTour
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Evaluate the committed vector of simultaneous marker tests. The
same clipped benchmark applies for every valid commitment. -/
noncomputable section
namespace Reservations.Incidence.Plan.Ranked.FamilyR
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Attachments Attachments.Connectors
set_option maxHeartbeats 2000000

theorem price_on_commit {n m k : ℕ} (F : FamilyR n m k)
    {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (a : Fin k → Action) (dec : (F.orders a).decisions (F.KC a))
    (g : ∀ i, (F.orders a).Limits x d t i) :
    TourAt c ((F.orders a).benchmark x d t + lpCost c x / 2 - ∑ i, t.gain i) := by
  obtain ⟨v,w,hw,ht⟩ := (F.orders a).tour hn hc hx d hd (F.KC_swapped a) (F.KC_odd a) dec
  refine ⟨v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => (F.orders a).save hx (g i)
  rw [sum_add_distrib] at hh
  unfold ConnectorsR.benchmark
  linarith only [hh]

end Reservations.Incidence.Plan.Ranked.FamilyR

namespace Reservations.Assembly.Discount.Cutoff.Orient.Timed
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 2300000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
variable (F : Finset (Fin L.m))
local notation "P" => Rotation.plan W F

local notation "D" => layout B full F
local notation "κ" => Windows.clipped d

local notation "ℓ" => bandNum L
variable (cut : (layout B full F).Staged (bandNum L) W.plan.b)
local notation "V" => valid B full F cut

def chosenPrice (a : Fin B.sites.card → Action) :=
  ((V).orders a).benchmark x (κ) (rates B full F) + 1/2 - ∑ l, (rates B full F).gain l

theorem chosen_tour (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (a : Fin B.sites.card → Action)
    (dec : ((V).orders a).decisions ((V).family.KC a)) :
    TourAt c (chosenPrice B full F cut a) := by
  have t := (V).family.price_on_commit (by omega) hc hx (κ) (fun e => d.adjusted_ge (c e))
    (rates B full F) a dec (limits B full F cut (fun _ _ h => cut.allowed_on h) a)
  rw [unit] at t
  exact t

theorem chosen_price (sub : F ⊆ B.sites) (a : Fin B.sites.card → Action)
    {p : ℝ} (paid : p ≤ 5.70 * (∑ l, (rates B full F).gain l)) :
    chosenPrice B full F cut a ≤ W.plan.oldPrice x (κ) + 1/2 - p/5.70 := by
  exact sub_le_sub (add_le_add (benchmark B full F cut sub a) le_rfl)
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 5.70)).mpr (by rwa [mul_comm]))

end Reservations.Assembly.Discount.Cutoff.Orient.Timed
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.Timed.chosen_tour
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.Timed.chosen_price
