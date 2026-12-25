import Reservations.SiteTodayForest
import Reservations.SiteTodayNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Select a single priced forest before constructing a completion (§11)

The price at a cutoff is computed from the contact network alone.
The logarithmic averaging argument selects the cutoff, then the
internal tree theorem selects the replacement labels. It suffices
to complete this one instance, with the actual quotient prices.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget PriceIntervals Incidence.Plan.Interleaved
set_option maxHeartbeats 3700000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (rx : RationalData x)
  {T K₀ : Labels (n+1)} (W : Realized L T)
  (full : ∀ R, (L.localPlan R).Full) (hc : IsMetric c)
  (hT : Bands.Greedy L.priorityKey T) {events : Finset ℝ}
  (P : Spokes.Partition events)

def charge := ∑ j ∈ levels L rx,
  budget (D.s j) (vPrice L rx j) (paidPieces full P rx j)

def earnings := ∑ i ∈ activeSpokes L rx, (item L rx i - Grid.spendable W i)

def merit (a : Cell) :=
  if hh : cutoff a ∈ Set.Ioc 0 0.07204 then
    (networks (levels L rx) (board L rx full) hh hc hT).total else 0

theorem select_price :
    ∃ a ∈ P.cells, earnings rx W ≤
      2.70 * merit rx full hc hT a + charge rx full P := by
  let J := levels L rx
  let sites := fun j => (contacts L rx j).sites
  let A := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.rate L (D.s j) (highLargeInc L) i
  let Z := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.fixed L (D.s j) i
  let C := ∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i
  have claims (a) (ha : a ∈ P.cells) :
      A*cutoff a + Z ≤ 2.70*merit rx full hc hT a + C +
        ∑ j ∈ J, penalty (D.s j) (vPrice L rx j) (losses L rx full j) a := by
    obtain ⟨same,wt,loss⟩ := realized (rx:=rx) full hc hT (legal P ha)
    rw [merit,dite_eq_left (legal P ha)]
    exact (networks J (board L rx full) (legal P ha) hc hT).all_rows W hc hT P ha J
      (vPrice L rx) (losses L rx full) sites (fun _ => highLargeInc L)
      rfl (fun _ _ => rfl) same wt loss
  obtain ⟨a,ha,pay⟩ := choose_layers P J D.s (vPrice L rx) (paidPieces full P rx)
    (losses L rx full) (merit rx full hc hT)
    (fun _ _ => (D.positive _).le) (fun j _ => v_nonnegative L rx j)
    (fun j _ a _ => losses_nonnegative L rx full j a) (fun _ _ => le_rfl) A Z C claims
  have score : (∑ j ∈ J, ∑ i ∈ sites j, s7 L (D.s j) (highLargeInc L) i) ≤
      2.70*merit rx full hc hT a + C + charge rx full P := by
    simp_rw [s7_total]
    rw [sum_add_distrib,← sum_mul]
    exact pay
  refine ⟨a,ha,?_⟩
  have bound := (total L rx full).trans score
  unfold earnings
  rw [sum_sub_distrib]
  have eq : (∑ i ∈ activeSpokes L rx, Grid.spendable W i) = C :=
    (levels_sum L rx (Grid.spendable W)).symm
  rw [eq]
  linarith only [bound]

/-- One physical network and one replacement graph at the selected price. -/
theorem select_graph (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K₀) :
    ∃ a, ∃ ha : a ∈ P.cells,
      let F := family (levels L rx) (board L rx full) (legal P ha) hc hT
      ∃ Y, (∀ j ∈ F.levels, ∀ K ∈ F.pieces j, F.validTree j K (Y j K)) ∧
        ∀ released, Nonempty (Repriced (levels L rx) (board L rx full)
          (legal P ha) hc hT W Y released) →
          let g := Grid.metricData hn hc hx unit hK
          TourAt c (3/2 + g.D D.u - (Grid.baseline W (g.H D.u)).full -
            (W.bonus - released + (earnings rx W - charge rx full P)/2.70)) := by
  obtain ⟨a,ha,score⟩ := select_price rx W full hc hT P
  refine ⟨a,ha,?_⟩
  let F := family (levels L rx) (board L rx full) (legal P ha) hc hT
  let B := networks (levels L rx) (board L rx full) (legal P ha) hc hT
  obtain ⟨Y,valid,claim⟩ := F.tour W hn hc unit hK hT
  refine ⟨Y,valid,?_⟩
  rintro released ⟨R⟩
  have t := claim R.switches R.e (B.atTime ∘ R.e) (beforeRepairs R.extra)
    (F.edited Y) R.agree R.price R.restore (add_comm _ _)
  rw [merit,dite_eq_left (legal P ha)] at score
  apply t.mono
  dsimp only [Grid.baseline,B,F]
  have bound : (earnings rx W - charge rx full P)/2.70 ≤
      (networks (levels L rx) (board L rx full) (legal P ha) hc hT).total := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [score]
  linarith only [bound,R.gain]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.select_graph
