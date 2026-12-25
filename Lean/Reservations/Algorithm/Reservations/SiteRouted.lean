import Reservations.SiteRestricted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Pricing only the retained rows
The credit for an incoming direction is supplied by rows from final
neighbors. Interior rows use the value spent by their entire chains.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 5100000
set_option maxRecDepth 5500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "𝕄" => restricted hn C L hc hK (T := T) 𝕣 P
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W 𝕣 P
local notation "J" => site_rowShare hn C L hc hK (T := T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W 𝕣 P
local notation "E" => Grid.excess x P.P


local notation "ℤ" => routed hn C L hc hK (T:=T) 𝕣

theorem routed_first (ha : P.P ∈ L.removals) :
    𝔻 ≤ ℤ P.P := by
  by_cases hr : 𝕣 ∈ P.P
  · rw [root_zero hn C L hc hK P hr]
    exact routed_nn hn C L hc hK 𝕣 _
  have hm := (𝕄).total (outbound C L P.P) (restricted_mass hn C L hc hK 𝕣 P ha)
  have h0 : 0 ≤ ∑ i ∈ (𝕄).live, (𝕄).kept i := sum_nonneg (𝕄).keep_nn
  rw [routed,ite_eq_right hr]
  refine (restricted_delta hn C L hc hK 𝕣 P ha).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h0).trans hm)
    (F_nn (parent_excess_nn P hx))).trans
      (mul_le_of_le_one_left (outgoing_floor C L _) (F_le _))

theorem routed_ordinary (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ outbound C L P.P) (hi : ordinaryRange E m) :
    𝔻 ≤ ℤ P.P - m/2 + F*((𝕄).extraDebit (poleFee P))/2 := by
  have h := (𝕄).ordinary_part (restricted_mass hn C L hc hK 𝕣 P ha) hm (range_ordinary hi)
  have hh := (𝕄).fee_le_extra (poleFee P) (fun u _ => poleFee_nn P hx u)
  have hf := F_nn (parent_excess_nn P hx)
  have hn' : 0 ≤ outbound C L P.P - m/2 := by linarith only [hm,outgoing_floor C L P.P]
  rw [routed,ite_eq_right hr]
  linarith only [mul_le_mul_of_nonneg_left h hf,mul_le_mul_of_nonneg_left hh hf,
    mul_le_of_le_one_left hn' (F_le E),restricted_delta hn C L hc hK (T:=T) 𝕣 P ha]
theorem routed_full (ha : P.P ∈ L.removals) :
    siteDelta hn C L hc hK (T := T) P ≤ headCoeff * ℤ P.P - savings L P := by
  unfold siteDelta
  linarith only [mul_le_mul_of_nonneg_left (routed_first hn C L hc hK (T := T) P ha)
    head_nn,localExtra_sum L P,best_nonpos L P]

theorem routed_half (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ outbound C L P.P) (hi : ordinaryRange E m) :
    siteDelta hn C L hc hK (T := T) P ≤
      headCoeff * (ℤ P.P - m/2) + halfExtra E - savings L P := by
  have ht := best_half L P hr ha (half_range hi)
  have h := mul_le_mul_of_nonneg_left
    (routed_ordinary hn C L hc hK (T := T) P hr ha hm hi) head_nn
  have hd := site_extra hn C L hc hK (T := T) P
  rw [show (𝕄).extraDebit (poleFee P) = (site_lossCell hn C L hc hK (T:=T) 𝕣 P).extraDebit (poleFee P) by rfl] at h
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  unfold siteDelta halfExtra
  linarith only [ht,h,hd,hle,localExtra_sum L P]


end Reservations.Laminar.HeadSite

#print axioms Reservations.Laminar.HeadSite.routed_half
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)
local notation "W" => siteWeights C L hc hK (T:=T) root
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "k" => skipped hc d.u

def routedReturn (U : Piece n) :=
  removedGap (k U) (Grid.excess x U) + (gamma:ℝ)*rho*(k U)*(routed hn C L hc hK (T:=T) root U/2)

theorem routedReturn_nn {U : Piece n} (hU : U ∈ members c) :
    0 ≤ routedReturn hn C L hc hK (T:=T) root U := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  exact add_nonneg (removed_gap_nn hk (Grid.excess_nn hx hU))
    (mul_nonneg (mul_nonneg (mul_nonneg gamma_nn (by norm_num [rho])) hk)
      (div_nonneg (routed_nn hn C L hc hK (T:=T) root U) zero_le_two))

theorem routed_node {U : Piece n} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(k U * onGrid d hn Q U) ≤ (gamma:ℝ)*rho*(k U * capQ L root U) +
      if U ∈ L.removals then routedReturn hn C L hc hK (T:=T) root U else 0 := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  have hg : 0 ≤ (gamma:ℝ)*rho := mul_nonneg gamma_nn (by norm_num [rho])
  unfold onGrid
  split
  · rename_i hu
    let A : (𝔽).Node := ⟨U,hu⟩
    have hcap := traffic_cap hn C 𝔼 hc hK (T := T) W root A (empty_prefers C W)
    change Q A ≤ capQ 𝔼 root U at hcap
    simp only [capQ,empty_removals,notMem_empty,or_false] at hcap
    by_cases hm : U ∈ L.removals
    · have hcut : Q A ≤ (2+Grid.excess x U)*Child.distribution (Grid.excess x U) := by
        refine hcap.trans ?_
        split
        · exact mul_nonneg (add_nonneg zero_le_two he) (F_nn he)
        exact le_rfl
      have hI := routed_traffic hn C L hc hK (T:=T) root («A»:=A) hm
      rw [capQ,ite_eq_left (.inr hm),mul_zero,mul_zero,zero_add,ite_eq_left hm]
      exact removed_skip hk he hcut hI
    simp only [hm,↓reduceIte,add_zero,capQ,or_false]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hk) hg
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L root (member_info hU).1)))
    (by split; exacts [routedReturn_nn hn C L hc hK root hU,le_rfl])

theorem routed_skipped :
    (gamma:ℝ)*rho*(∑ A : (𝔽).Node, k A.val * Q A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(k U * capQ L root U)) +
    (∑ U ∈ members c ∩ L.removals, routedReturn hn C L hc hK (T:=T) root U) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C 𝔼 hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).1
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => routed_node hn C L hc hK root hU


end Reservations.Laminar.HeadSite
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

theorem routed_payment :
    (gamma:ℝ)*𝔾 + L.sumFinal (noFlow root) ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(skipped hc d.u U * capQ L root U)) +
      (∑ U ∈ members c ∩ L.removals, routedReturn hn C L hc hK (T:=T) root U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) root
  have h₁ := saved_flow hn C L hc hK (T := T) root hw
  have h₂ := routed_skipped hn C L hc hK (T := T) root
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) root) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.routed_payment
