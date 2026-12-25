import Reservations.HeadT1Aggregate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Cancellation of the continuation in Proposition head:sum
The continuation at each child is paid by the same term of the
joint bill. Only the local loss and the skipped term remain to be
compared with the other allowances.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 3800000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n
local notation "𝔽" => ofBands (𝔇) 𝕟
local notation "𝕢" => HeadT1.traffic 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
local notation "𝕪" => HeadT1.localMass 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣

def shiftPay (P : (𝔇).Region) (U : Finset (Fin (n+1))) : ℝ :=
  P.outer U * Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))

def chainLocal :=
  ∑ A : (𝔽).Node, ((mu:ℝ)*birth hc (𝔇).u A.val*𝕪 A +
      (rho:ℝ)*skipped hc (𝔇).u A.val*𝕢 A)

theorem reached_le_local (hw : HeadT1.PrefersRemaining C 𝕃 W) :
    reachedLoss 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 ≤
      chainLocal hc hx C ht W + (rho:ℝ)*(𝕃).sumFinal shiftPay := by
  have h := mul_le_mul_of_nonneg_left (HeadT1.flow_paid 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 hw)
    (by norm_num [rho] : 0 ≤ (rho:ℝ))
  rw [HeadT1.reachedLoss_nodes]
  refine le_trans ?_ (add_le_add le_rfl h)
  unfold chainLocal
  rw [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun A _ => le_of_eq (by unfold HeadT1.three; ring)

def afterContinuation (U : Finset (Fin (n+1))) :=
  chainRoom (s := s) (hs := hs) hc hx U -
    (if U ∈ Grid.active hc (𝔇).u (𝕃).removals then
      HeadPole.contCoeff*(arrival hc (𝔇).u U * (𝕃).atFinal shiftPay U) else 0)

theorem after_sum :
    (∑ U ∈ members c, afterContinuation (s := s) (hs := hs) hc hx U) =
      (∑ U ∈ members c, chainRoom (s := s) (hs := hs) hc hx U) -
      HeadPole.contCoeff*(𝕃).sumFinal shiftPay := by
  have he : (𝕃).sumFinal shiftPay =
      Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal shiftPay) :=
    ((𝕃).atFinal_bill hc shiftPay).symm
  rw [he,Grid.bill,mul_sum]
  unfold afterContinuation
  rw [sum_sub_distrib]
  congr 1
  rw [Grid.active,sum_filter]
  exact sum_congr rfl fun U hU => by simp [mem_filter,hU]

def localBalance (β : ℝ) :=
  (gamma:ℝ)*chainLocal hc hx C ht W -
    (∑ U ∈ members c, afterContinuation (s := s) (hs := hs) hc hx U) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision))

theorem reached_le_localBalance (hw : HeadT1.PrefersRemaining C 𝕃 W) (β : ℝ) :
    reachedBalance hc hx C ht W β ≤ localBalance hc hx C ht W β := by
  unfold reachedBalance localBalance
  rw [after_sum (s := s) (hs := hs) hc hx]
  unfold HeadPole.contCoeff
  linarith only [mul_le_mul_of_nonneg_left (reached_le_local hc hx C ht W hw) HeadPole.gamma_nn]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.reached_le_localBalance
