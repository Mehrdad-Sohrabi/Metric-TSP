import Reservations.SiteNextLimits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Charging displaced links at actual adjusted prices

At each selected site the displacement rate is the largest one allowed
by the band and the displaced edge. Thus no guessed real thresholds are
needed to form the finite menu of quotes.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
local notation "κ" => Windows.clipped d

def premiumCap (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) :=
  min Bands.ratio ((κ) e / L.adjustedUnit i - 1)

def prices (D : SiteData W.plan m k) := tariff D fun l => premiumCap L (D.site l) (D.e l)

def increment (D : SiteData W.plan m k) :=
  (∑ l, D.surplus x (κ) (prices D) l) + ∑ l, (prices D).gain l

theorem premiumCap_spec (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) :
    L.adjustedUnit i * (1+premiumCap L i e) ≤ (κ) e := by
  rw [mul_comm,←le_div_iff₀ (L.adjustedUnit_pos i),add_comm,←le_sub_iff_add_le]
  exact min_le_right _ _

theorem premiumCap_ge (L : d.Schedules hx) (i : Fin L.m) (e : Label (n+1)) {r : ℝ}
    (band : r ≤ Bands.ratio) (price : L.adjustedUnit i * (1+r) ≤ (κ) e) :
    r ≤ premiumCap L i e := by
  rw [mul_comm,←le_div_iff₀ (L.adjustedUnit_pos i),add_comm,←le_sub_iff_add_le] at price
  exact le_min band price

theorem saved_nonneg (l : Fin k) :
    0 ≤ D.surplus x (κ) (prices D) l := by
  let i := D.site l
  obtain ⟨sa,sb⟩ := W.second_window i
  obtain ⟨ra,rb⟩ := W.repair_window i
  refine D.surplus_nonneg x (κ) (prices D) l (d.adjusted_window sa sb).1
    (d.adjusted_window ra rb).1 ?_ ?_
  · exact (rate_trial L i).trans (W.rate i).symm
  change (L.step i).rate x ≤ 1
  rw [rate_trial]
  exact rate_ceiling L i

theorem price_floor (W : Realized L T) (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit hK
    W.plan.oldPrice x (κ) ≤
      1 + g.D d.u - (baseline W (g.H d.u)).full - L.joint hc - W.bonus := by
  intro g
  have h := W.joint_price hn hc unit hK hT
  have edge (i) : W.plan.oldIncome x (κ) i = W.gain i + W.debit i + W.unspent i :=
    (W.exact_gain i).symm
  simp only [oldPrice,edge,Realized.bonus,sum_add_distrib]
  dsimp only [baseline,g]
  rw [show (κ) = (fun e => d.adjusted (c e)) by rfl]
  linarith only [h]

theorem routed_tour (R : Routed D) (V : SiteValidMix D) (hn : 3 ≤ n+1)
    (hc : IsMetric c) (unit : lpCost c x = 1) :
    TourAt c (W.plan.oldPrice x (κ) + 1/2 - increment D) := by
  have lim : ∀ a l, (V.orders a).Limits x (κ) (prices D) l :=
    R.limits V (fun l => premiumCap L (D.site l) (D.e l)) (fun _ => min_le_left _ _)
  have b := fun a => V.benchmark_bound x (κ) (prices D) a
    (fun l => premiumCap_spec L (D.site l) (D.e l))
  apply (V.tour hn hc hx unit (fun e => d.adjusted_ge (c e)) (prices D) lim b).mono
  exact le_of_eq (by unfold increment; ring)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.routed_tour
#print axioms Reservations.Assembly.Discount.Cutoff.price_floor
