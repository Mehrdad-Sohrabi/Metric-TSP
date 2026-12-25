import Reservations.SiteRootSavings
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1 Cover Twins
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "Y" => localMass hn C 𝔼 hc hK (T := T) W root
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W root
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T := T) W root

theorem saved_flow (hw : PrefersRemaining C L W) :
    contCoeff * (∑ B : (𝔽).Node, birth hc d.u B.val * (Q B - Y B)) +
      L.sumFinal (noFlow root) ≤ contCoeff * L.sumFinal shift := by
  rw [total_flow,Bands.Schedules.sumFinal,Bands.Schedules.sumFinal,mul_sum,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [mul_left_comm,mul_left_comm contCoeff P.price,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  by_cases h : root ∈ P.P
  · obtain ⟨h₁,h₂⟩ := zero_node hn C 𝔼 hc hK (T := T) W root (regionNode hn P) (Or.inl h)
    rw [h₁,h₂,sub_zero,mul_zero,zero_add,mul_sum]
    refine sum_le_sum fun U hU => ?_
    unfold noFlow
    split
    · exact le_rfl
    exact mul_nonneg cont_nn (shift_nn P hx ((L.localPlan P).final_sub hU))
  have he : ∑ U ∈ (L.localPlan P).final, noFlow root P U = 0 := by
    refine sum_eq_zero fun U hU => ?_
    exact ite_eq_right (fun hr => h ((P.mem_children.mp ((L.localPlan P).final_sub hU)).2 hr))
  rw [he,add_zero]
  exact mul_le_mul_of_nonneg_left (site_remaining_continuation hn C L hc hK W root P hw)
    cont_nn

theorem saved_payment :
    (gamma:ℝ)*𝔾 + L.sumFinal (noFlow root) ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(skipped hc d.u U * capQ L root U)) +
      (∑ U ∈ members c ∩ L.removals, liveReturn C L hc root U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) root
  have h₁ := saved_flow hn C L hc hK (T := T) root hw
  have h₂ := live_skipped_sum hn C L hc hK (T := T) W root hw
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) root) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4700000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕄" => HeadT1.bestSplit 𝕃

theorem saved_account (X β : ℝ) :
    siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) X β -
      atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 - (𝕃).sumFinal (noFlow 𝕣) ≤
    (gamma:ℝ) * (X - 2 * chargeTotal hc (𝔇).u (roots c 𝕣) -
        Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣)) +
    (∑ P : (𝔇).Region, P.price * HeadT1.priceChange 𝕃 𝕄 P) -
    ((𝕃).sumFinal extraHead +
      (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals,
        HeadT1.removedGap (skipped hc (𝔇).u U) (Grid.excess x U))) -
    HeadPole.contCoeff * (𝕃).sumFinal shiftPay -
    (HeadPole.headCoeff*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision)) +
    (R:ℝ)*(𝕃).art := by
  have h₁ := saved_debit hc 𝕃 𝕄 (HeadT1.best_ok 𝕃)
  have h₂ := site_room_sum (s := s) (hs := hs) hc hx
  rw [after_sum,chainRoom_total] at h₂
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := mixed_head_bill (s := s) (hs := hs) hc hx
  unfold siteHeadCharge HeadPole.headCoeff
  linarith only [h₁,h₂,h₃,h₄]

end Reservations.Review.Initial

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝔼" => everyEdge (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C 𝕃 hc ht (T := K₀) 𝕣
local notation "𝔻" => site_secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
local notation "𝕏" => rootNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣

theorem root_charge_saved (β : ℝ) :
    rootChargeAt hc hx C ht β - atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 ≤
      rootBalance hc hx C ht β + (R:ℝ)*(𝕃).art := by
  have h₀ := saved_account (s := s) (hs := hs) hc hx 𝕏 β
  have h := saved_payment 𝕟 C 𝕃 hc ht (T := K₀) 𝕣
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, liveReturn C 𝕃 hc 𝕣 U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold rootChargeAt rootBalance
  unfold rootNeed at h₀ ⊢
  rw [site_delta_sum]
  simp only [rootChange,liveReturn,sum_add_distrib,← mul_sum] at h h₀ ⊢
  linarith only [h,h₀]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.root_charge_saved
