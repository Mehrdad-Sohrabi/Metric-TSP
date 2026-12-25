import Reservations.JointSpokeTotal
import Reservations.SiteRootNet
import Reservations.TreeOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Net requirements after paying (S7)
A selected spoke site uses its spoke discount. Its ordinary margin
is charged inside the forest calculation. An unselected site uses
its own ordinary margin directly. These sets are disjoint by definition.
-/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules
set_option maxHeartbeats 3800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} (rx : RationalData x) {T K : Finset (Label (n+1))}
    (W : Realized L T)

def rest (cost : Fin L.m → ℝ) (i : Fin L.m) :=
  L.price i * cost i -
    if i ∈ activeSpokes L rx then item L rx i else spendable W i

theorem rest_sum (cost : Fin L.m → ℝ) :
    (∑ i, (L.price i * cost i - spendable W i)) = (∑ i, rest rx W cost i) +
      ∑ i ∈ activeSpokes L rx, (item L rx i - spendable W i) := by
  have ident (i : Fin L.m) : L.price i * cost i - spendable W i =
      rest rx W cost i + if i ∈ activeSpokes L rx then item L rx i - spendable W i else 0 := by
    unfold rest
    split <;> ring
  simp_rw [ident]
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]

namespace ForestPlan
variable {rx W} (P : ForestPlan rx W)

def quotes (hc : IsMetric c) (H D₀ : ℝ) (S R : ConnectorQuote c x) :=
  (guaranteed W hc).best (P.build.offers hc H D₀ S R)

def Required (hc : IsMetric c) (H D₀ : ℝ) (S R : ConnectorQuote c x)
    (cost : Fin L.m → ℝ) (surviving child : ℝ) : Prop :=
  let A := P.quotes hc H D₀ S R
  (∑ i, rest rx W cost i) + surviving - child + P.charge +
    2.70*(P.released + floorPrice L hc - W.bonus) ≤ 13.51*A.split + 1.04*A.later

theorem deliver (hn : 3 ≤ n+1) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (S R : ConnectorQuote c x) {cost : Fin L.m → ℝ} {surviving child : ℝ}
    (due : let g := metricData hn hc hx unit ht
      P.Required hc (g.H D.u) (g.D D.u) S R cost surviving child) :
    let g := metricData hn hc hx unit ht
    ∃ (A : Additional) (other : Fin L.m → ℝ),
      Modified W hc (g.H D.u) (g.D D.u) A ∧
      (∀ i, L.price i * cost i ≤ spendable W i + other i) ∧
      (∑ i, other i) + surviving - child ≤ 13.51*A.split + 1.04*A.later + 2.70*A.spokes := by
  intro g
  refine ⟨P.quotes hc (g.H D.u) (g.D D.u) S R,fun i => L.price i * cost i - spendable W i,
    Modified.best W (no_improvement W hc _ _) (P.build.modified hn hc unit ht hT S R),?_,?_⟩
  · intro i
    exact le_of_eq (by ring)
  · let H := g.H D.u
    let D₀ := g.D D.u
    have bonus : (P.build.offers hc H D₀ S R).spokes ≤ (P.quotes hc H D₀ S R).spokes :=
      le_max_right _ _
    dsimp only [Required] at due
    rw [rest_sum rx W cost]
    dsimp only [H,D₀,g] at *
    linarith only [due,P.earnings full hc S R (g.H D.u) (g.D D.u),bonus]

end ForestPlan
#print axioms ForestPlan.deliver
end Reservations.Assembly.Discount
