import Reservations.MixedHeadPoles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The two prices for the same eligible split
The exact exterior comparison leaves the precision allowance unused.
The corresponding head balance never exceeds the previous nonmixed
second balance. Both inequalities are for the very same choice of
schedule, also used in the table transfer.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 4700000

theorem mixed_exterior_exact {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx) (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) :
    L.mixedScore (HeadT1.bestSplit L) + (Column.precision:ℝ) ≤
      3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x D.u := by
  obtain ⟨μ,hμ,f,rows,hz⟩ := L.mixed_priced_of_endpoints plain mixed hn
    (HeadT1.bestSplit L) (HeadT1.best_ok L)
  have hcost := tourOpt_le hc (L.grid_cost hn hc lambdaExt_nonneg
    (show 0 ≤ (Column.delta:ℝ) by norm_num [Column.delta]) (by norm_num [Column.delta])
    μ hμ f rows)
  rw [unit] at hcost
  rw [Bands.Schedules.multiplier]
  linarith only [hcost,hz]

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "W" => HeadT1.firstWeights C 𝕃 hc ht (T := K₀) 𝕣

def mixedBalance (β : ℝ) : ℝ :=
  secondBalance hc hx C ht W β +
    ∑ P : (𝔇).Region, P.price * HeadT1.priceChange 𝕃 𝕄 P

def mixedPoleBalance (β : ℝ) : ℝ :=
  (∑ P : (𝔇).Region, P.price * HeadT1.mixedDue 𝕟 C 𝕃 hc ht (T := K₀) P) -
    (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals, ownRoom (x := x) (s := s) (hs := hs) hc U) -
    (poleCost:ℝ)*(3/2-β+precision)

theorem mixed_le_second (β : ℝ) :
    mixedBalance hc hx C ht β ≤ secondBalance hc hx C ht W β := by
  refine add_le_of_nonpos_right (sum_nonpos fun P _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos ((𝔇).positive P.level).le (HeadT1.best_nonpos 𝕃 P)

theorem mixed_le_poles (β : ℝ) :
    mixedBalance hc hx C ht β ≤ mixedPoleBalance hc hx C ht β := by
  have h := HeadT1.all_mixed 𝕟 C 𝕃 hc ht (T := K₀)
  have h' : (𝕃).sumFinal HeadT1.localExtra = (𝕃).sumFinal extraHead := rfl
  rw [h'] at h
  unfold mixedBalance secondBalance mixedPoleBalance
  linarith only [h]

theorem mixed_charge_bound (β : ℝ) :
    mixedCharge hc hx C ht hn2 𝕄 β - atSites 𝕃 (memberBill 𝕃) ≤
      mixedBalance hc hx C ht β + (R:ℝ)*(𝕃).art := by
  refine (mixed_reached hc hx C ht hn2 𝕄 (HeadT1.best_ok 𝕃) W β).trans ?_
  exact add_le_add (add_le_add (reached_le_second hc hx C ht W
    (HeadT1.first_prefers C 𝕃 hc ht 𝕣) β) le_rfl) le_rfl

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.mixed_charge_bound
#print axioms Reservations.Review.Initial.mixed_exterior_exact
#print axioms Reservations.Review.Initial.mixed_le_poles
