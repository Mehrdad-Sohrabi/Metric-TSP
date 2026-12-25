import Reservations.RegionalCreditFunds
import Reservations.SpokeAdvanceFloor
import Reservations.SiteTodayFamily

/-! Keep the unused share of the exact ordinary-tree slack while
constructing replacement trees. Every actual selected family leaves
at least the unchanged component integral available. -/
noncomputable section
namespace Reservations.Bands.Schedules.ContactFamily
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
open Incidence Incidence.Plan Incidence.Plan.Interleaved
open Assembly.Discount.Cutoff
set_option maxHeartbeats 2300000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {K₀ T : Labels n} (F : ContactFamily P T)

def windows (hT : Greedy P.priorityKey T) :=
  WindowFamily.fromContacts hT F.levels F.h F.contacts F.widths F.free

/-- The replacements need only the actual selected window rent. -/
theorem edited_exact (Q : Realized P T) (hc : IsMetric c) (hT : Greedy P.priorityKey T) :
    ∃ Y : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
      cost (clipped d) (F.edited Y) - F.correction ≤
        cost (clipped d) Q.plan.full + (F.windows hT).earned := by
  have ex (j) (hj : j ∈ F.levels) (K) (hk : K ∈ F.pieces j) :
      ∃ Z, F.validTree j K Z ∧ F.change j K Z ≤
        (∑ e ∈ F.old j K, widthLeft d j (F.h j) e) -
        ∑ e ∈ insideEdges K, widthLeft d j (F.h j) e * x e := by
    obtain ⟨cell,sub,ne,join⟩ := F.valid j hj K hk
    obtain ⟨Z,low,ac,reach,kept,price⟩ := replace_reached hT hc (F.widths j hj)
      (F.contacts j) hk cell sub ne join
    refine ⟨Z,⟨low,ac,reach,kept⟩,?_⟩
    unfold change childTree old rest
    linarith only [price]
  choose! Z valid bound using ex
  have le : (∑ j ∈ F.levels, ∑ K ∈ F.pieces j, F.change j K (Z j K)) ≤
      (F.windows hT).earned := sum_le_sum fun j hj => sum_le_sum (bound j hj)
  refine ⟨Z,valid,?_⟩
  rw [F.edited_cost Z hT valid,Q.full,correction]
  change _ ≤ (∑ e ∈ T, clipped d e) + _
  simp only [change,sum_sub_distrib,sum_add_distrib] at le ⊢
  linarith only [le]

theorem tour_with_credit (W : Realized P T)
    (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hK : IsKruskal (-c) K₀) (hT : Greedy P.priorityKey T) (save : ℝ)
    (paid : (F.windows hT).earned + save ≤ priceSlack W) :
    ∃ Y : ℤ → Piece n → Labels n,
      (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
      ∀ {m k : ℕ} {Q : Plan n m} {E : Interleaved Q k} (D : MultilevelSchedule E)
        (e : Fin k ≃ F.Index) (s : Fin k → ℝ) (added omitted : Edges n),
        F.Matches D e → (∀ i, D.Budget x (clipped d) i (F.units e i) (F.widthsAt e i) (s i)) →
        D.Restoration → beforeRepairs E + omitted = F.edited Y + added →
        TourAt c (3/2 + (Grid.metricData hn hc hx unit hK).D d.u -
          (Column.u:ℝ) * (Grid.metricData hn hc hx unit hK).H d.u -
          (∑ i, W.gain i) - W.bonus - save - F.improvement W Q e s added omitted) := by
  obtain ⟨Y,hY,hprice⟩ := F.edited_exact W hc hT
  refine ⟨Y,hY,?_⟩
  intro m k Q E D e s added omitted agree budget restore complete
  have t := D.core_tour hn hc hx (clipped d) (fun _ => d.adjusted_ge _)
    (F.units e) (F.widthsAt e) s budget restore
  rw [unit,F.correction_eq D e agree] at t
  have diff := congrArg (cost (clipped d)) complete
  rw [cost_add,cost_add] at diff
  have exactBase := Grid.full_slack_eq W hc hn unit hK hT
  rw [show (fun e => d.adjusted (c e)) = clipped d by rfl] at exactBase
  have old : ordinarySavings W.plan x (clipped d) =
      ((∑ i, W.gain i) + (∑ i, W.debit i) + (∑ i, W.unspent i)) := by
    unfold ordinarySavings
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (W.exact_gain i).symm
  apply t.mono
  rw [improvement,old,Realized.bonus,sum_add_distrib]
  linarith only [diff,hprice,exactBase,paid]

end Reservations.Bands.Schedules.ContactFamily

namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Labels n} {h : ℝ} (J : Finset ℤ)
    (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

theorem selected_window_price :
    ((family J A hh hc hT).windows hT).earned + Grid.floorPrice L hc ≤ priceSlack W := by
  refine Persistence.window_price _ W hc hT ?_
  intro j _ K hK
  change K ∈ (family J A hh hc hT).pieces j at hK
  rw [selects J A hh hc hT j] at hK
  exact Board.at_location hK

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Bands.Schedules.ContactFamily.tour_with_credit
#print axioms Reservations.Assembly.Discount.Cutoff.selected_window_price
