import Reservations.SiteNextOffers
import Reservations.SiteTodayResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A joint receipt from actual ranked connectors and the selected spoke plan

The split and later-contact coefficients can both use the best ranked
connector outcome. Each can fall back to the ordinary positive list.
The spoke coefficient can also use this outcome when its local
replacement would be too expensive.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}

def available (W : Realized L T) := max (freed W) (W.bonus + offerGain W)

def splitValue (W : Realized L T) (hc : IsMetric c) :=
  available W + max 0 (windowBalance L hc) - windowBalance L hc

def laterValue (W : Realized L T) (hc : IsMetric c) :=
  available W + max 0 (windowBalance L hc)

def factorBill (W : Realized L T) (hc : IsMetric c) :=
  13.51 * splitValue W hc + 1.04 * laterValue W hc

def options (W : Realized L T) (hc : IsMetric c) : Additional :=
  ⟨splitValue W hc,laterValue W hc,laterValue W hc⟩

theorem options_valid (W : Realized L T) (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T) :
    let g := metricData hn hc hx unit hK
    Modified W hc (g.H d.u) (g.D d.u) (options W hc) := by
  intro g
  rcases max_choice (freed W) (W.bonus + offerGain W) with pick|pick
  · have eq : options W hc = guaranteed W hc := by
      simp only [options,splitValue,laterValue,available,pick,guaranteed]
    rw [eq]
    exact no_improvement W hc _ _
  have good := offer_bound W hn hc unit hK hT
  dsimp only [Modified,improvement,options,splitValue,laterValue,available,g]
  rw [pick]
  refine ⟨fun _ => good.mono ?_, fun _ => good.mono ?_, fun _ => good.mono ?_⟩ <;>
    exact le_of_eq (by unfold Bands.Schedules.joint windowBalance Grid.floorPrice; ring)

variable {rx : RationalData x} {h δ : ℝ}

def spokeCost (W : Realized L T) (hc : IsMetric c) (rx : RationalData x) (charge fee : ℝ) :=
  min (earnings rx W - 2.70 * laterValue W hc)
    (charge + 2.70 * (fee + Grid.floorPrice L hc - W.bonus))

theorem spokeCost_mono (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (charge : ℝ) {x y : ℝ} (le : x ≤ y) :
    spokeCost W hc rx charge x ≤ spokeCost W hc rx charge y :=
  min_le_min le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add le le_rfl) le_rfl) (by norm_num)))

theorem receipt_join (B : Receipt rx W h δ) (hc : IsMetric c)
    (ok : Modified W hc h δ (options W hc))
    {price : Fin L.m → ℝ} {b child : ℝ}
    (fund : (∑ i, rest rx W price i) + b - child +
        spokeCost W hc rx B.charge B.released ≤ factorBill W hc) :
    ∃ (A : Additional) (other : Fin L.m → ℝ), Modified W hc h δ A ∧
      (∀ i, L.price i * price i ≤ spendable W i + other i) ∧
      (∑ i, other i) + b - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  let z := W.bonus - B.released + (earnings rx W - B.charge) / 2.70 - Grid.floorPrice L hc
  let A : Additional := ⟨splitValue W hc,laterValue W hc,max (laterValue W hc) z⟩
  have valid : Modified W hc h δ A := by
    refine ⟨ok.1,ok.2.1,?_⟩
    change improvement c _ _ (_ + max (laterValue W hc) z)
    rcases max_choice (laterValue W hc) z with e|e
    · rw [e];exact ok.2.2
    rw [e]
    exact fun _ => B.tour.mono (le_of_eq (by unfold z;ring))
  refine ⟨A,fun i => L.price i * price i - spendable W i,valid,
    fun _ => le_of_eq (by ring),?_⟩
  rw [rest_sum rx W price]
  have low : earnings rx W ≤ spokeCost W hc rx B.charge B.released + 2.70*A.spokes := by
    have s : laterValue W hc ≤ A.spokes := le_max_left _ _
    have t : z ≤ A.spokes := le_max_right _ _
    rw [spokeCost,←sub_le_iff_le_add,le_min_iff]
    unfold z at t
    rw [sub_le_iff_le_add,←le_sub_iff_add_le',div_le_iff₀ (by norm_num)] at t
    constructor <;> linarith only [s,t]
  change (∑ i, rest rx W price i) + earnings rx W + b - child ≤ factorBill W hc + 2.70*A.spokes
  linarith only [low,fund]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.receipt_join
#print axioms Reservations.Assembly.Discount.Cutoff.options_valid
