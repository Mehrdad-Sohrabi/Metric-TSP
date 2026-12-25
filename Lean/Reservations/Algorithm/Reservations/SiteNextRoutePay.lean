import Reservations.SiteNextBatch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Charging a batch of routes to the actual available connector quote
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
namespace Route.Batch
variable {S : Finset (Fin L.m)} (B : Batch W S) {H : (fundedRequests L p q t l w).Selection}
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (openBill : ∀ i ∈ S, lowPairUsed L i ∧ 0 < netBill rx H a W i)

include hc hT openBill
theorem pack {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ 1.15)
    (priced : ∀ i ∈ S, ∀ e ∈ B.pool i, Financed L i e r) :
    Packed W rx H a full S r := by
  have good : ∀ i ∈ S, farClass L i :=
    fun i h => needed_class (pair_positive (openBill i h).1 hc hT (openBill i h).2)
  have pay : (B.select good).Covers rx H a r :=
    ⟨lo,hi,fun i h => ⟨(openBill i h).1,(openBill i h).2,priced i h _ (B.chosen h).1⟩⟩
  have out : Packed W rx H a full (∅ ∪ (B.select good).sites) (0 + r) :=
    .add .empty (B.select good) (B.passes good full) pay
  rw [empty_union,zero_add] at out
  exact out

theorem split_pack
    (off : ∀ i ∈ S, (L.localPlan (L.site i)).allocated (L.step i) = 0)
    (edge : ∀ i ∈ S, ∀ e ∈ B.pool i, L.adjustedUnit i * (1+0.064) ≤ Windows.clipped d e) :
    Packed W rx H a full S 1.145 := by
  apply B.pack hc hT full openBill (by norm_num) (by norm_num)
  exact fun i h e he => paid_split
    (needed_class (pair_positive (openBill i h).1 hc hT (openBill i h).2)) (off i h) (edge i h e he)

theorem later_pack
    (off : ∀ i ∈ S, HalfAway L i)
    (edge : ∀ i ∈ S, ∀ e ∈ B.pool i, L.adjustedUnit i * (1+0.071) ≤ Windows.clipped d e) :
    Packed W rx H a full S 1.037 := by
  apply B.pack hc hT full openBill (by norm_num) (by norm_num)
  exact fun i h e he => paid_later
    (needed_class (pair_positive (openBill i h).1 hc hT (openBill i h).2)) (off i h) (edge i h e he)

end Route.Batch
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Batch.split_pack
#print axioms Reservations.Assembly.Discount.Cutoff.Route.Batch.later_pack
