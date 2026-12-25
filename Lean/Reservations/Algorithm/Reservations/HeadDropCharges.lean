import Reservations.HeadDropSum
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying every skipped term of the initial comparison
The arrival payment for a small cell includes the precise threshold
factor on its skipped debit. A larger cell may pay the full cut. No
skipped payment is required at a root cell or a removed cell.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open TSPGap RecursiveTSP Column Grid Child
set_option maxHeartbeats 2400000

theorem gap_nn {k e : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e) : 0 ≤ gapCharge k e := by
  have ha : 0 ≤ (alpha:ℝ) := by norm_num [alpha]
  have hg := HeadPole.gamma_nn
  have hr : 0 ≤ (rho:ℝ) := by norm_num [rho]
  unfold gapCharge
  split <;> positivity

theorem removed_gap_nn {k e : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e) : 0 ≤ removedGap k e := by
  have hg := HeadPole.gamma_nn
  have hr : 0 ≤ (rho:ℝ) := by norm_num [rho]
  unfold removedGap
  split <;> positivity

def own (e b a : ℝ) :=
  if e ≤ (y0:ℝ) then (gamma:ℝ)*mu*b*1.5*e*distribution e
  else (gamma:ℝ)*a*(loss (coeff e) e + max 0 (2-e)/1272 - e/2)

theorem skip_paid {e k : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k) (b a : ℝ) :
    own e b a + (gamma:ℝ)*rho*(k*((2+e)*distribution e)) ≤ localLoss e b k a := by
  unfold own localLoss
  split
  · exact le_of_eq (by ring)
  have hn := mul_nonneg (mul_nonneg HeadPole.gamma_nn (by norm_num [rho] : 0 ≤ (rho:ℝ)))
    (mul_nonneg hk (add_nonneg zero_le_two he))
  linarith only [mul_le_mul_of_nonneg_left (HeadPole.F_le e) hn]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 4500000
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
local notation "𝕪" => HeadT1.localMass 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣

def ownRoom (U : Finset (Fin (n+1))) :=
  let e := Grid.excess x U
  let a := arrival hc (𝔇).u U
  if 𝕣 ∈ U then a*((gamma:ℝ)*(Child.localTerm (Child.coeff e) e - 2*e))
  else HeadT1.own e (birth hc (𝔇).u U) a

def extraHead (P : (𝔇).Region) (V : Finset (Fin (n+1))) :=
  HeadPole.chainJoint P V - HeadPole.contCoeff*shiftPay P V

theorem extra_final (U : Finset (Fin (n+1))) :
    (𝕃).atFinal extraHead U = (𝕃).atFinal HeadPole.chainJoint U -
      HeadPole.contCoeff*(𝕃).atFinal shiftPay U := by
  unfold Bands.Schedules.atFinal extraHead
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun P _ => ?_
  split
  · rfl
  ring

def skipDue (U : Finset (Fin (n+1))) :=
  (gamma:ℝ)*rho*(skipped hc (𝔇).u U * HeadT1.capQ 𝕃 𝕣 U)

theorem room_at {U : Finset (Fin (n+1))} (hU : U ∈ members c) :
    (if U ∈ Grid.active hc (𝔇).u (𝕃).removals then
      arrival hc (𝔇).u U * (𝕃).atFinal extraHead U + ownRoom (x := x) (s := s) (hs := hs) hc U
    else 0) + skipDue (s := s) (hs := hs) hc hx U ≤
      afterContinuation (s := s) (hs := hs) hc hx U := by
  obtain ⟨ha,hb,hk,hba⟩ := prices_nn hc (shift_ok (𝔇)) hU
  have he := Grid.excess_nn hx hU
  unfold afterContinuation chainRoom ownRoom skipDue
  dsimp only
  by_cases h : U ∈ Grid.active hc (𝔇).u (𝕃).removals
  · simp only [ite_eq_left h]
    have hm := (mem_filter.mp h).2.1
    rw [extra_final]
    by_cases hr : 𝕣 ∈ U
    · rw [ite_eq_left hr,ite_eq_left hr,HeadT1.capQ,ite_eq_left (.inl hr)]
      linarith only [HeadT1.gap_nn hk he]
    rw [ite_eq_right hr,ite_eq_right hr,HeadT1.capQ,ite_eq_right (not_or.mpr ⟨hr,hm⟩)]
    unfold HeadPole.contCoeff
    linarith only [HeadT1.skip_paid he hk (birth hc (𝔇).u U) (arrival hc (𝔇).u U)]
  simp only [ite_eq_right h]
  rw [zero_add,sub_zero,HeadT1.gapAt]
  by_cases hm : U ∈ (𝕃).removals
  · rw [ite_eq_left hm,HeadT1.capQ,ite_eq_left (.inr hm),mul_zero,mul_zero]
    exact HeadT1.removed_gap_nn hk he
  rw [ite_eq_right hm]
  have h0 : arrival hc (𝔇).u U = 0 := le_antisymm
    (not_lt.mp fun hp => h (mem_filter.mpr ⟨hU,hm,hp⟩)) ha
  have h1 := le_antisymm (hba.trans_eq h0) hb
  have h2 : skipped hc (𝔇).u U = 0 := by simp [skipped,h0,h1]
  rw [h2,zero_mul,mul_zero]
  exact HeadT1.gap_nn le_rfl he

theorem room_sum :
    (𝕃).sumFinal extraHead +
      (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals, ownRoom (x := x) (s := s) (hs := hs) hc U) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) ≤
      ∑ U ∈ members c, afterContinuation (s := s) (hs := hs) hc hx U := by
  have he : (𝕃).sumFinal extraHead =
      Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal extraHead) :=
    ((𝕃).atFinal_bill hc extraHead).symm
  have h := sum_le_sum (s := members c) fun U hU => room_at (s := s) (hs := hs) hc hx hU
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr (show Grid.active hc (𝔇).u (𝕃).removals ⊆ members c from filter_subset _ _),
    sum_add_distrib] at h
  rw [he]
  exact h

theorem chainLocal_payment (hw : HeadT1.PrefersRemaining C 𝕃 W) :
    (gamma:ℝ)*chainLocal hc hx C ht W ≤
    HeadPole.headCoeff * (∑ P : (𝔇).Region, P.price * 𝕪 (HeadT1.regionNode 𝕟 P)) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) := by
  have h := HeadT1.sum_skipped 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 hw
  have hr : 0 ≤ (gamma:ℝ)*rho :=
    mul_nonneg HeadPole.gamma_nn (by norm_num [rho])
  unfold chainLocal skipDue HeadPole.headCoeff
  rw [sum_add_distrib]
  simp only [mul_assoc (mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  linarith only [mul_le_mul_of_nonneg_left h hr]

end Reservations.Review.Initial
