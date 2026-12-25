import Reservations.HeadT1Balance
import Reservations.PathTotals
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Separating the path term R·art from the head comparison
The charge in Proposition head:sum contains R(t_v − B_v − p_v).
The path incidence ledger uses the opposite sign. The equations here
identify the two quantities on the same schedule, and express the
residual head price entirely through losses and head allowances.
-/
noncomputable section
namespace Reservations.HeadPole
open TSPGap RecursiveTSP Finset Classical Column Grid Bands.Region.Schedule
set_option maxHeartbeats 2800000

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx) (P : d.Region)

/-- The B_v allowance on original articulations, or the supplemental
allowance H′ on other children, plus continuation and savings. -/
def chainJoint (U : Finset (Fin (n+1))) : ℝ :=
  let e := Grid.excess x P.P
  let r := Grid.excess x U
  let b := P.outer U
  headCoeff * ((if articulation P U then min b (1/2) else 0) +
    supplement e r b (articulation P U) * Child.distribution e) +
    contCoeff*b*Child.distribution (min e r) + saved r b

theorem chain_joint (U : Finset (Fin (n+1))) :
    chainJoint P U = jointDue P U + (R:ℝ)*netArt P U := by
  have hr : (R:ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by decide +kernel)
  have h : (R:ℝ)*articulationFee P U =
      headCoeff * (if articulation P U then min (P.outer U) (1/2) else 0) := by
    unfold articulationFee headCoeff
    split
    · field_simp
    · ring
  unfold chainJoint jointDue netArt
  dsimp only
  linarith only [h]

theorem chain_final (U : Finset (Fin (n+1))) :
    L.atFinal chainJoint U = L.atFinal jointDue U + (R:ℝ)*L.atFinal netArt U := by
  unfold Bands.Schedules.atFinal
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun P _ => ?_
  split
  · exact chain_joint P U
  · ring

end Reservations.HeadPole

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Bands.Region.Schedule
set_option maxHeartbeats 3800000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

def chainRoom (U : Finset (Fin (n+1))) : ℝ :=
  let e := Grid.excess x U
  let a := arrival hc (𝔇).u U
  let k := skipped hc (𝔇).u U
  let b := birth hc (𝔇).u U
  if U ∈ Grid.active hc (𝔇).u (𝕃).removals then
    a*((𝕃).atFinal HeadPole.chainJoint U) +
      (if 𝕣 ∈ U then a*((gamma:ℝ)*(Child.localTerm (Child.coeff e) e - 2*e)) +
          HeadT1.gapCharge k e
       else HeadT1.localLoss e b k a)
  else HeadT1.gapAt hc 𝕃 U

theorem chainRoom_total :
    (∑ U ∈ members c, chainRoom (s := s) (hs := hs) hc hx U) =
      (∑ U ∈ members c, headRoom (s := s) (hs := hs) hc hx U) +
      (R:ℝ)*(𝕃).art := by
  have he : (𝕃).art = Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal netArt) :=
    ((𝕃).atFinal_bill hc netArt).symm
  rw [he,Grid.bill,Grid.active,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  simp only [chainRoom,headRoom,cellRoom,Grid.active,mem_filter,and_iff_right hU,
    HeadT1.gapAt,HeadPole.chain_final]
  by_cases hm : U ∈ (𝕃).removals
  · simp [hm]
  by_cases ha : 0 < arrival hc (𝔇).u U <;> simp [hm,ha] <;> ring

def chainBalance (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    (β : ℝ) : ℝ :=
    (∑ U ∈ members c, ((gamma:ℝ)*memberLoss hc hx C ht W U -
      chainRoom (s := s) (hs := hs) hc hx U)) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision))

theorem headBalance_eq_art
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) :
    headBalance hc hx C ht W β = chainBalance hc hx C ht W β + (R:ℝ)*(𝕃).art := by
  unfold headBalance chainBalance
  rw [sum_sub_distrib,sum_sub_distrib,chainRoom_total (s := s) (hs := hs) hc hx]
  ring

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.headBalance_eq_art
