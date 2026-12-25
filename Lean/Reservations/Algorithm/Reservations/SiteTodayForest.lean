import Reservations.SiteTodayActual
import Reservations.SiteTodayComplete
import Reservations.SiteTodayDeficit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical network reduction for the forest input of §§11–12

The only remaining graph construction here is reattachment of the
ordinary steps to the edited component forests. The loss and both
families of credits in the forest plan are the evaluated physical
quantities, with the reached-piece part paid by the original margin.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget PriceIntervals
set_option maxHeartbeats 4300000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x}
  {T : Labels (n+1)} {W : Realized L T}
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c)
  (hT : Bands.Greedy L.priorityKey T) {events : Finset ℝ}
  (P : Spokes.Partition events) {released : ℝ}

theorem legal {a : Cell} (ha : a ∈ P.cells) :
    cutoff a ∈ Set.Ioc 0 0.07204 :=
  ⟨lt_of_lt_of_le (by norm_num) (cell_bound P ha).1,(cell_bound P ha).2⟩

def Completes (rx : RationalData x) (W : Realized L T) (released : ℝ) : Prop :=
  ∀ a, ∀ ha : a ∈ P.cells,
    let F := family (levels L rx) (board L rx full) (legal P ha) hc hT
    ∀ Y, (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) →
      Nonempty (Reattachment (levels L rx) (board L rx full) (legal P ha) hc hT W Y released)

def paidPieces (rx : RationalData x) (j : ℤ) :=
  (∑ a ∈ P.cells, width a * losses L rx full j a)/2

def forestPlan (R : Completes full hc hT P rx W released) : ForestPlan rx W where
  events := events
  partition := P
  v := vPrice L rx
  b := paidPieces full P rx
  loss := losses L rx full
  released := released
  vnn := fun j _ => v_nonnegative L rx j
  lnn := fun j _ a _ => losses_nonnegative L rx full j a
  cover := fun _ _ => le_rfl
  complete := by
    intro a ha
    let F := family (levels L rx) (board L rx full) (legal P ha) hc hT
    refine ⟨F,rfl,fun _ _ => rfl,fun Y valid => ?_⟩
    obtain ⟨R₀⟩ := R a ha Y valid
    refine ⟨R₀.completePlan,?_⟩
    exact realized (rx:=rx) full hc hT (legal P ha)

theorem actual_charge (R : Completes full hc hT P rx W released) :
    (forestPlan full hc hT P R).charge =
      ∑ j ∈ levels L rx, Spokes.budget (D.s j) (vPrice L rx j) (paidPieces full P rx j) := rfl

include hT in
theorem physical_margin (rx : RationalData x) (W : Realized L T) (j : ℤ) {a : Cell}
    (ha : a ∈ P.cells) :
    let t := ceiling D j (cutoff a)
    ((T.filter fun e => t ≤ c e).card : ℝ) + losses L rx full j a / 2 +
      (∑ i ∈ L.active t, W.ψ t i) ≤
      (∑ e ∈ levelSet c t, x e) + ∑ i ∈ L.active t, W.charge t i := by
  dsimp only
  rw [losses,dite_eq_left (legal P ha)]
  exact (board L rx full j).margin W (window D j (legal P ha)) hT

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.forestPlan
#print axioms Reservations.Assembly.Discount.Cutoff.physical_margin
