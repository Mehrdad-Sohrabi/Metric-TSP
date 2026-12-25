import Reservations.SpokeAdvanceCapCharge
import Reservations.SpokeAdvanceFloorTour
import Reservations.SpokeAdvanceClassFinal

/-! The §11 tour for an arbitrary selection of boards. All loss terms,
including the charge for physical completion, are paid by the same
ordinary list. The raw cut credit is retained in the sampled loss bound. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Live
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals Incidence.Plan.Interleaved
set_option maxHeartbeats 3000000
set_option maxRecDepth 10800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T K : Labels n}
  (J : Finset ℤ) (A : ∀ j, Board L j) (W : Realized L T) (hc : IsMetric c)
  (hT : Bands.Greedy L.priorityKey T)
  (I : ℤ → Fin L.m → ℝ) (wt : ∀ j i, (∑ V ∈ (A j).P.children i, (A j).P.wt i V) = I j i)

def margin := (∑ j ∈ J, ∑ i ∈ (A j).P.sites, s7 L (d.s j) (I j) i) -
    ∑ j ∈ J, ∑ i ∈ (A j).P.sites, Grid.spendable W i

def reserve := ∑ j ∈ J, 0.118 * d.s j * (A j).reserve

def score (a : Cell) :=
  if hh : cutoff a ∈ Set.Ioc 0 0.07204 then (networks J A hh hc hT).liveTotal else 0

include wt in
theorem selection_with_price (P : Spokes.Partition (Thresholds.events L J))
    {price : ℝ} (bound : Thresholds.worth P (liveLosses A) ≤ price) :
    ∃ h : ℝ, ∃ hh : h ∈ Set.Ioc 0 0.07204,
      margin J A W I ≤ 2.70 * (networks J A hh hc hT).liveTotal +
        (18.55 * price + reserve J A) := by
  let sites := fun j => (A j).P.sites
  let u := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i
  let z := ∑ j ∈ J, ∑ i ∈ sites j, Spokes.fixed L (d.s j) i
  let spent := ∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i
  let v := fun j => (A j).reserve
  let b := fun j => (∑ a ∈ P.cells, width a * liveLosses A j a)/2
  have legal (a) (ha : a ∈ P.cells) : cutoff a ∈ Set.Ioc 0 0.07204 :=
    ⟨lt_of_lt_of_le (by norm_num) (cell_bound P ha).1,(cell_bound P ha).2⟩
  have claim (a) (ha : a ∈ P.cells) :
      u * cutoff a + z ≤ 2.70 * score J A hc hT a + spent +
        ∑ j ∈ J, penalty (d.s j) (v j) (liveLosses A j) a := by
    let hh := legal a ha
    obtain ⟨same,weight,_⟩ := actual_networks J A hh hc hT
    rw [score,dite_eq_left hh]
    refine (networks J A hh hc hT).all_live_rows W hc hT P ha J v (liveLosses A)
      sites I rfl (fun _ _ => rfl) same (fun j i _ => (weight j i).trans (wt _ _)) ?_
    intro j
    rw [liveLosses,dite_eq_left hh]
    exact (A j).arranged_active hh _ (selects J A hh hc hT j)
  obtain ⟨a,ha,pay⟩ := choose_layers P J d.s v b (liveLosses A) (score J A hc hT)
    (fun _ _ => (d.positive _).le) (fun j _ => (A j).reserve_nn)
    (fun j _ a _ => live_losses_nn A j a) (fun _ _ => le_rfl) u z spent claim
  have eq : (∑ j ∈ J, budget (d.s j) (v j) (b j)) =
      18.55 * Thresholds.worth P (liveLosses A) + reserve J A := by
    rw [Thresholds.worth,reserve,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Spokes.budget,Windows.floorPrice,mul_assoc]
  rw [score,dite_eq_left (legal a ha),eq] at pay
  have total : margin J A W I = u * meanHeight + z - spent := by
    unfold margin
    simp_rw [s7_total]
    rw [sum_add_distrib,←sum_mul]
  refine ⟨_,legal a ha,?_⟩
  rw [total]
  linarith only [pay,bound]

include wt hT in
theorem tour_with_price {price : ℝ}
    (bound : ∀ P : Spokes.Partition (Thresholds.events L J),
      Thresholds.worth P (liveLosses A) ≤ price)
    (hn : 3 ≤ n) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit hK
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (margin J A W I -
        (18.55 * price + reserve J A))/2.70)) := by
  obtain ⟨P⟩ : Nonempty (Spokes.Partition (Thresholds.events L J)) :=
    PriceIntervals.partition _ (by norm_num)
  obtain ⟨h,hh,earned⟩ := selection_with_price J A W hc hT I wt P (bound P)
  let F := family J A hh hc hT
  let B := networks J A hh hc hT
  obtain ⟨Y,valid,claim⟩ := F.tour_with_credit W hn hc unit hK hT
    (Grid.floorPrice L hc) (selected_window_price J A hh hc hT W)
  obtain ⟨R⟩ := completion_exists J A hh hc hT Y W valid
  have t := claim R.switches R.e (B.atTime ∘ R.e) (beforeRepairs R.extra)
    (F.edited Y) R.agree R.price R.restore (add_comm _ _)
  apply t.mono
  dsimp only [Grid.baseline,B,F]
  have score : (margin J A W I - (18.55 * price + reserve J A))/2.70 ≤
      (networks J A hh hc hT).liveTotal := by
    rw [div_le_iff₀ (by norm_num)]
    linarith only [earned]
  linarith only [score,R.live_gain,Quotient.completion_paid J A hh hT W hc Y valid]

include wt in
theorem selection (P : Spokes.Partition (Thresholds.events L J)) :
    ∃ h : ℝ, ∃ hh : h ∈ Set.Ioc 0 0.07204,
      margin J A W I ≤ 2.70 * (networks J A hh hc hT).liveTotal +
        (18.55 * (priceSlack W - L.joint hc) + reserve J A) :=
  selection_with_price J A W hc hT I wt P (live_integral A P hT W hc)

include wt hT in
theorem tour (hn : 3 ≤ n) (unit : lpCost c x = 1) (hK : IsKruskal (-c) K) :
    let g := Grid.metricData hn hc hx unit hK
    TourAt c (3/2 + g.D d.u - (Grid.baseline W (g.H d.u)).full -
      (Grid.floorPrice L hc + (margin J A W I -
        (18.55 * (priceSlack W - L.joint hc) + reserve J A))/2.70)) :=
  tour_with_price J A W hc hT I wt (fun P => live_integral A P hT W hc) hn unit hK

end Reservations.Assembly.Discount.Cutoff.Live
#print axioms Reservations.Assembly.Discount.Cutoff.Live.tour
