import CloudWallCharged
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The common threshold may be chosen after all the physical tours
have been computed. Any adequately priced internal trees and any valid
cart suffice, with no search over globally optimal completions. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing PriceIntervals
open Bands.Schedules Spokes Assembly Assembly.Discount.Cutoff Paper.Cable
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

variable {n : ℕ} {q : Reservations.Prices (n+1)} {x : Vec (n+1)}
  {d : Bands (realCost q) x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)}
  (W : Realized L T) (hc : IsMetric (realCost q)) (rx : RationalData x)
  (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
  {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204)

local notation "𝕁" => Discount.levels L rx
local notation "𝔸" => board L rx full
local notation "ℱ" => family (𝕁) (𝔸) hh hc hT
local notation "ℬ" => networks (𝕁) (𝔸) hh hc hT
local notation "δ" => Windows.clipped d

def Emits (ts : List (List ℕ)) : Prop :=
  ∃ (Y : ℤ → Piece (n+1) → Labels (n+1)) (valid : Assembly.Discount.Cutoff.Valid (ℱ) Y)
    (B : Quotient.Cart (𝕁) (𝔸) hh W) (es : Rows) (rows : List Paper.Cable.Source),
    cost (δ) ((ℱ).edited Y) - (ℱ).correction ≤
      cost (δ) W.plan.full + ((ℱ).windows hT).earned ∧
    (∃ S : (Quotient.cartRun (𝕁) (𝔸) hh hT W hc Y B valid).switches.Rule,
      Nonempty (S.switches.Printed (realCost q) es rows)) ∧
    Reservations.Price.run (input q,es,rows) ∈ ts

theorem emitted_mate (hn : 3 ≤ n+1) (hq : Reservations.Metric q)
    (unit : lpCost (realCost q) x = 1) (ht : IsKruskal (-(realCost q)) K)
    (positive : ∀ i, 0 < (L.trial i).x)
    {ts : List (List ℕ)} (produce : ∀ {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204),
      Emits W hc rx full hT hh ts) :
    let g := Grid.metricData hn hc hx unit ht
    ∃ tour ∈ ts, ∃ v : MetricTSP.IsTour (n+1) tour,
      cycleCost q v ≤ mateTest W hc rx (capDue W) (g.H d.u) (g.D d.u) := by
  intro g
  let A := board L rx full
  obtain ⟨P⟩ : Nonempty (Spokes.Partition (Thresholds.events L (𝕁))) :=
    PriceIntervals.partition _ (by norm_num)
  obtain ⟨h,hh,earn⟩ := Live.selection_with_price (𝕁) A W hc hT (fun _ => highLargeInc L)
    (fun _ i => Discount.weights_sum L i) P (Shore.integral A P hT hc (prices_capDue hc hT W))
  obtain ⟨Y,v,B,es,rows,costY,⟨S,⟨w⟩⟩,mem⟩ := produce hh
  let R := Quotient.cartRun (𝕁) A hh hT W hc Y B v
  obtain ⟨htour,paid⟩ := R.charged hn hq unit ht costY S w
  refine ⟨_,mem,htour,paid.trans ?_⟩
  have reserve : Live.reserve (𝕁) A ≤ Reservations.Directed.childRoom hc L :=
    vertices_paid hc rx
  unfold mateTest
  apply sub_le_sub_left
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by norm_num)]
  linarith only [earn,reserve,earnings_with_mate_fees W rx full positive]

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.emitted_mate
