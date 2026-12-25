import Reservations.JointSpokeContacts
import Reservations.JointOmission
import Reservations.JointThree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Aggregating the spoke discounts on their actual price levels
The remaining comparison takes the finite partition, the piece
construction and the unselected margin as inputs. The support,
weights, averaging and charge for all selected sites are derived.
-/
noncomputable section
namespace Reservations.Assembly.Discount
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules PriceIntervals
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (rx : RationalData x) {T K : Finset (Label (n+1))}

def levels := (activeSpokes L rx).image (fun i => (L.site i).level)
def item (i : Fin L.m) :=
  L.price i * (highImprovement L rx i - highUnused L rx i + spokeCharge L rx i)

def payment (i : Fin L.m) := if i ∈ activeSpokes L rx then item L rx i else 0

theorem total (full : ∀ R, (L.localPlan R).Full) :
    (∑ i ∈ activeSpokes L rx, item L rx i) ≤
      ∑ j ∈ levels L rx, ∑ i ∈ (contacts L rx j).sites,
        Spokes.s7 L (D.s j) (highLargeInc L) i := by
  rw [← levels_sum L rx (item L rx)]
  refine sum_le_sum fun j _ => sum_le_sum fun i hi => ?_
  obtain ⟨h,hj⟩ := mem_filter.mp (show i ∈ atLevel L rx j from hi)
  obtain ⟨hs,hz,_,pos⟩ := (mem_filter.mp h).2
  have p : D.s j = L.price i := by rw [← hj];rfl
  rw [p]
  exact selected_line L rx i hs (full _) hz pos

variable {L}
structure ForestPlan (W : Realized L T) where
  events : Finset ℝ
  partition : Spokes.Partition events
  v : ℤ → ℝ
  b : ℤ → ℝ
  loss : ℤ → PriceIntervals.Cell → ℝ
  released : ℝ
  vnn : ∀ j ∈ levels L rx, 0 ≤ v j
  lnn : ∀ j ∈ levels L rx, ∀ a ∈ partition.cells, 0 ≤ loss j a
  cover : ∀ j ∈ levels L rx, (∑ a ∈ partition.cells, width a * loss j a)/2 ≤ b j
  complete : ∀ a ∈ partition.cells, ContactFamily.Available W (levels L rx) v loss
    (fun j => (contacts L rx j).sites) (fun _ => highLargeInc L) released a

namespace ForestPlan
variable {rx} {W : Realized L T} (P : ForestPlan rx W)

def build : SpokeInputs W :=
  ⟨levels L rx,P.events,P.partition,P.v,P.b,P.loss,fun j => (contacts L rx j).sites,
    fun _ => highLargeInc L,P.released,P.vnn,P.lnn,P.cover,P.complete⟩

def charge := ∑ j ∈ levels L rx, Spokes.budget (D.s j) (P.v j) (P.b j)

theorem paid (full : ∀ R, (L.localPlan R).Full) :
    (∑ i ∈ activeSpokes L rx, (item L rx i - spendable W i)) ≤ P.build.income + P.charge := by
  rw [sum_sub_distrib]
  have h := levels_sum L rx (spendable W)
  unfold SpokeInputs.income build charge
  dsimp only
  unfold levels
  rw [h]
  exact le_trans (sub_le_sub (total L rx full) le_rfl) (le_of_eq (by unfold levels; ring))

theorem earnings (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c)
    (S R : ConnectorQuote c x) (H D₀ : ℝ) :
    (∑ i ∈ activeSpokes L rx, (item L rx i - spendable W i)) ≤
      2.70*(P.build.offers hc H D₀ S R).spokes + P.charge +
      2.70*(P.released + floorPrice L hc - W.bonus) := by
  apply (P.paid full).trans
  have h : P.build.released = P.released := rfl
  dsimp only [SpokeInputs.offers]
  rw [h]
  exact le_of_eq (by ring)

end ForestPlan
#print axioms ForestPlan.earnings
end Reservations.Assembly.Discount
