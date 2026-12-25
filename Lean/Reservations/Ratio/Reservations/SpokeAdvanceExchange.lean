import Reservations.SpokeAdvanceAccounting

/-! The exact fee of the rebuilt cart, separating purchases and label savings
on ordinary sites from the reduction already earned by omitted edges. -/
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
local notation "𝓓" => debit J A hh hT W

def changeAt (i : Fin L.m) :=
  ((∑ e ∈ bought (B.take i) (B.more i), δ e) - (B.take i).saving) -
    ((∑ e ∈ ℛ i, δ e) - forfeited W i)

omit [NeZero n] in
theorem ordinary_sum (f : Fin L.m → ℝ) :
    (∑ i, f (g₀ i)) = ∑ i ∈ 𝕆, f i := by
  rw [← sum_coe_sort (𝕆) f]
  exact Equiv.sum_comp ((𝕆).orderIsoOfFin rfl).toEquiv (fun i => f i.val)

theorem bought_sum :
    (∑ i ∈ 𝕆, changeAt J A hh hT W B i) =
      (∑ i ∈ 𝕆, ∑ e ∈ B.more i, δ e) +
        (∑ i, (δ (ℨ i).mate + δ (ℨ i).link - (ℨ i).saving)) -
      (∑ i ∈ 𝕆, ∑ e ∈ ℛ i, δ e) + ∑ i, forfeited W (g₀ i) := by
  let net := fun i => δ (B.take i).mate + δ (B.take i).link - (B.take i).saving
  have he (i) : changeAt J A hh hT W B i =
      (∑ e ∈ B.more i, δ e) + net i - (∑ e ∈ ℛ i, δ e) + forfeited W i := by
    have hn : (B.take i).link ∉ B.more i := fun h => (B.paid i).no_link h rfl
    rw [changeAt,bought,sum_insert (B.paid i).no_current,sum_insert hn]
    unfold net
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← ordinary_sum J A hh net,
    ordinary_sum J A hh (forfeited W)]

theorem fee_exchange (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v ≤ orderedCost J A hh hc hT W +
      ∑ i ∈ 𝕆, changeAt J A hh hT W B i := by
  apply le_trans (fee_le J A hh hc hT Y W v (feasible_cart J A hh hT W hc Y B v))
  change cost (δ) (protectedLabels (ℱ) Y + extra J A hh hc hT (ℵ) + forestEdges J A hh) +
    (∑ i, (δ (ℨ i).mate + δ (ℨ i).link - (ℨ i).saving)) +
      (ℬ).reductions - (netPrice d W.plan ((ℱ).edited Y) + (ℬ).forestPrice) ≤ _
  rw [cost_add,cost_add,exact_spokes J A hh hc hT,netPrice,savings_total J A hh W,
    ← removed_balance J A hh hT W hc,bought_sum]
  linarith only [kept_cost J A hh hT W hc Y v, extra_cost J A hh hT W hc Y B]

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.fee_exchange
