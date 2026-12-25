import CloudWallCap
import Reservations.SpokeAdvanceClassFinal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Charge any actual quotient cart using its own paid purchases.
This exposes the computable completion, without minimizing a global
price over all legal subsets of edges. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
open PriorityRefund Incidence.Plan.Interleaved
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {h : ℝ} {j : ℤ} {e : Label n} {P : Fin n → Prop}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
  (hc : IsMetric c) (Y : ℤ → Piece n → Labels n) (B : Cart J A hh W)
local notation "ℱ" => family J A hh hc hT
local notation "𝕋" => removed J A hh hT W
local notation "𝕆" => others J A hh
local notation "ℛ" => retainedAt J A hh hT W
local notation "g₀" => original J A hh
local notation "σ₀" => sequence J A hh hc hT
local notation "ℨ" => (fun r => B.take (g₀ r))
local notation "ℵ" => Finset.val (additions J A hh hT W hc Y B)
local notation "ℳ" => initial J A hh hc hT Y (ℵ)
local notation "𝒟" => template J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "𝒩" => beforeOrd J A hh hc hT (σ₀) (g₀) (ℨ) (ℳ)
local notation "δ" => Windows.clipped d
local notation "ℬ" => networks J A hh hc hT
local notation "𝒮" => fixed J A hh hT W hc Y
local notation "𝓓" => PriorityRefund.debit J A hh hT W

def cartChoice : Choice L (g₀) :=
  (ℨ, additions J A hh hT W hc Y B)

theorem cart_price (v : Valid (ℱ) Y) :
    fee J A hh hc hT Y W (cartChoice J A hh hT W hc Y B) ≤
      orderedCost J A hh hc hT W + ∑ i ∈ 𝕆, changeAt J A hh hT W B i := by
  change cost (δ) (protectedLabels (ℱ) Y + extra J A hh hc hT (ℵ) + forestEdges J A hh) +
    (∑ i, (δ (ℨ i).mate + δ (ℨ i).link - (ℨ i).saving)) +
      (ℬ).reductions - (netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice) ≤ _
  rw [cost_add,cost_add,exact_spokes J A hh hc hT,netPrice,savings_total J A hh W,
    ← removed_balance J A hh hT W hc,bought_sum]
  linarith only [kept_cost J A hh hT W hc Y v, extra_cost J A hh hT W hc Y B]

theorem cart_bonus (v : Valid (ℱ) Y) :
    fee J A hh hc hT Y W (cartChoice J A hh hT W hc Y B) ≤ W.bonus := by
  have site {i} (hi : i ∈ 𝕆) : changeAt J A hh hT W B i + (∑ j ∈ J, 𝓓 j i) ≤
      W.balance i + W.unspent i :=
    (le_add_of_nonneg_right (gain_nn J A hh W B i)).trans (price_site J A hh hT W hc B hi)
  have paid := sum_le_sum (s:=𝕆) fun _ hi => site hi
  rw [sum_add_distrib,add_comm] at paid
  refine (cart_price J A hh hT W hc Y B v).trans ?_
  refine ((add_le_add (order_bound J A hh hT W hc) le_rfl).trans paid).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    add_nonneg (W.balance_nonneg hc hT i) (W.unspent_nonneg i)

def cartRun (v : Valid (ℱ) Y) : Repriced J A hh hc hT W Y W.bonus :=
  Built.pricedPlan (feasible_cart J A hh hT W hc Y B v)
    ((fee_iff J A hh hc hT Y W (cartChoice J A hh hT W hc Y B) _).mp
      (cart_bonus J A hh hT W hc Y B v))

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.cart_bonus
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.cartRun
