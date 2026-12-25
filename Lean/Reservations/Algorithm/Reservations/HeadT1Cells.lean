import Reservations.HeadT1Payment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From the actual restoration integral to the local prices of §8.8

Small root-free children use Eq. head:T1 including skipped levels.
Above y₀ the restoration rebate is exactly the last subtraction in
Eq. head:local. Root-containing children retain their clearing charge.
The cell bound below exposes the chain losses still to be assigned
against the path, local and continuation amounts.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open TSPGap RecursiveTSP Finset Classical Column Grid Child
set_option maxHeartbeats 3500000

/-- The allowance for a cell's own loss, after accounting for restoration. -/
def localLoss (e s k a : ℝ) : ℝ :=
  if e ≤ (y0:ℝ) then
    (gamma:ℝ)*(((mu:ℝ)*s*1.5*e + (rho:ℝ)*k*(2+e))*distribution e)
  else (gamma:ℝ)*(a*(loss (coeff e) e + max 0 (2-e)/1272 - e/2) + (rho:ℝ)*k*(2+e))

theorem localLoss_le {e s k a : ℝ} (he : 0 ≤ e) (hs : 0 ≤ s) (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hp : a = (mu:ℝ)*s+(rho:ℝ)*k) :
    localLoss e s k a ≤ a*((gamma:ℝ)*(localTerm (coeff e) e - restore e)) + gapCharge k e := by
  unfold localLoss gapCharge
  split
  · rename_i h
    have hn : 0 ≤ (rho:ℝ)*k := mul_nonneg (by norm_num [rho]) hk
    have ht := small_cell he h (coeff e) hs hn hp
    linarith only [mul_le_mul_of_nonneg_left ht HeadPole.gamma_nn]
  · rename_i h
    have hy : 1/154 ≤ e :=
      (show (1:ℝ)/154 ≤ y0 by norm_num [y0]).trans (le_of_not_ge h)
    have h' := restore_le e
    rw [restoreBound,ite_eq_left hy] at h'
    rw [localTerm,ite_eq_right h]
    linarith only [mul_le_mul_of_nonneg_left h' (mul_nonneg ha HeadPole.gamma_nn)]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 3500000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

def cellRoom (U : Finset (Fin (n+1))) : ℝ :=
  let e := Grid.excess x U
  let a := arrival hc (𝔇).u U
  let k := skipped hc (𝔇).u U
  let b := birth hc (𝔇).u U
  if U ∈ Grid.active hc (𝔇).u (𝕃).removals then
    a*((𝕃).atFinal HeadPole.jointDue U) +
      (if 𝕣 ∈ U then a*((gamma:ℝ)*(Child.localTerm (Child.coeff e) e - 2*e)) +
          HeadT1.gapCharge k e
       else HeadT1.localLoss e b k a)
  else HeadT1.gapCharge k e

theorem cellRoom_total :
    ∑ U ∈ members c, cellRoom (s := s) (hs := hs) hc hx U ≤
      Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx) +
      HeadT1.gaps hc x (𝔇).u := by
  unfold Grid.bill Grid.active HeadT1.gaps
  rw [sum_filter,← sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨ha,hb,hk,_⟩ := prices_nn hc (shift_ok (𝔇)) hU
  unfold cellRoom
  dsimp only
  simp only [Grid.active,mem_filter,and_iff_right hU]
  split
  · unfold localRoom HeadT1.rootOrRestore
    split
    · exact le_of_eq (by ring)
    · have hp : arrival hc (𝔇).u U =
          (mu:ℝ)*birth hc (𝔇).u U+(rho:ℝ)*skipped hc (𝔇).u U := by
        unfold skipped
        rw [mul_div_cancel₀ _ (by norm_num [rho] : (rho:ℝ) ≠ 0)]
        ring
      linarith only [HeadT1.localLoss_le (Grid.excess_nn hx hU) hb hk ha hp]
  · rw [zero_add]

/-- The finite cost still to be paid, expressed at the member cells. -/
def cellChargeDue (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    (β : ℝ) : ℝ :=
  (gamma:ℝ)*(4*HeadT1.top (𝔇) + losses hc hx C ht W) + atSites 𝕃 (memberCharge 𝕃) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision) +
      ∑ U ∈ members c, cellRoom (s := s) (hs := hs) hc hx U)

theorem charge_le_cells
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) :
    charge hc hx C ht hn2 β ≤ cellChargeDue hc hx C ht W β := by
  refine (charge_le_remaining hc hx C ht hn2 W β).trans ?_
  unfold remaining cellChargeDue
  linarith only [cellRoom_total (s := s) (hs := hs) hc hx]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.charge_le_cells
