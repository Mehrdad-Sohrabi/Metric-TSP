import Reservations.SiteActivation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Paying the skipped-price part of activation
An incoming credited row loses at most its original volume times
the probability of discarding the cell. Interior deletion rows are
separately covered by the loss already spent on their chains.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
  (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W 𝕣
local notation "𝔸" => adjOf C


theorem active_traffic {A : (𝔽).Node} (ha : A.val ∈ L.removals)
    (ok : FinalCredit C L m en) :
    traffic hn C 𝔼 hc hK (T:=T) W 𝕣 A ≤
    routed hn C L hc hK (T:=T) 𝕣 en A.val - m A.val +
      m A.val * Child.distribution (Grid.excess x A.val) := by
  have hI := routed_traffic hn C L hc hK (T:=T) 𝕣 en ha
  obtain ⟨hm,hq,_,hr⟩ := ok _ ha
  by_cases hroot : 𝕣 ∈ A.val
  · rw [hr hroot,sub_zero,zero_mul,add_zero]
    exact hI
  have hf := F_nn (excess_nonneg x hx A.val ((𝔽).ne _ A.property))
  have hbound := routed_floor hn C L hc hK (T:=T) 𝕣 en A.val hroot
  have hstep := mul_le_of_le_one_right (sub_nonneg.mpr hq) (F_le (Grid.excess x A.val))
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : ∃ v, A.val = {v}
  · rw [(zero_node hn C 𝔼 hc hK (T:=T) W 𝕣 A (Or.inr hs)).1]
    exact add_nonneg (sub_nonneg.mpr (hq.trans hbound)) (mul_nonneg hm hf)
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv (fun h => hs ⟨v,h⟩)
  refine le_trans (b:=support C L 𝕣 en A.val * Child.distribution (Grid.excess x A.val) +
    interior hn C L hc hK (T:=T) 𝕣 en A.val) ?_ ?_
  swap
  · rw [routed,ite_eq_right hroot]; linarith only [hstep]
  have he : traffic hn C 𝔼 hc hK (T := T) W 𝕣 A =
      ∑ r : HeadTripod.Rows C, if Cleared C 𝕣 r.1 then 0 else
        enters hn C 𝔼 hc hK (T := T) W 𝕣 r.1 r.2 A := by
    rw [traffic,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by by_cases h : Cleared C 𝕣 j <;> simp [h]
  rw [he,support_rows,sum_mul,interior,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases hm : withoutPair L 𝕣 en (source C r)
  · simpa only [hm,not_true_eq_false,and_false,ite_false,zero_mul,zero_add,and_true] using
      enters_spent hn C L hc hK (T:=T) 𝕣 ha ⟨B,hb⟩ r
  simp only [hm,not_false_eq_true,and_false,ite_false,add_zero,and_true]
  split
  · split
    · exact mul_nonneg (volume_nn hx _) hf
    rw [zero_mul]
  rename_i hcl
  have hw := site_prefers C L hc hK (T:=T) 𝕣
  have h := (enters_le hn C 𝔼 hc hK (T:=T) W 𝕣 r.1 r.2 A hcl ⟨B,hb⟩).trans
    (start_bound hn C L hc hK W hw ha r.1 r.2)
  exact h


theorem skip_reserve {k e I m Q a : ℝ} (hk : 0 ≤ k) (he : 0 ≤ e)
    (hm : 0 ≤ m) (hi : m ≤ I) (h2 : m ≤ 2) (ha : a ≤ 1)
    (hcut : Q ≤ (2+e)*Child.distribution e)
    (hq : Q ≤ I-m + m*Child.distribution e) :
    (gamma:ℝ)*rho*(k*Q) ≤ removedGap k e +
      (rho:ℝ)*k*((gamma:ℝ)*(I-m/2)-gain e m a) := by
  have hs : 0 ≤ (rho:ℝ)*k := mul_nonneg (by norm_num [rho]) hk
  have hv := mul_le_mul_of_nonneg_left (gain_le (m:=m) he ha) hs
  have hs' := mul_nonneg hs gamma_nn
  unfold removedGap
  split
  · have hh : Q ≤ 306.5*e + I-m/2-max 0 (m-3*e)/2 := by
      rw [max_def]
      split
      · have hq' := mul_le_mul_of_nonneg_left (show Child.distribution e ≤ 154*e from min_le_right _ _) hm
        linarith only [hq,hq',mul_le_mul_of_nonneg_right h2 he]
      rename_i hh
      linarith only [he,hq,mul_le_of_le_one_right hm (F_le e),hh]
    linarith only [hv,mul_le_mul_of_nonneg_left hh hs']
  have h : Q ≤ 2+e := hcut.trans (mul_le_of_le_one_right (add_nonneg zero_le_two he) (F_le _))
  have hv' : Q ≤ 2+e + I-m/2-max 0 (m-3*e)/2 := by
    rw [max_def]
    split <;> linarith only [h,hi,hm,he]
  linarith only [hv,mul_le_mul_of_nonneg_left hv' hs']

theorem mark_bounds (ok : FinalCredit C L m en) {U : Piece (n+1)} (hu : U ∈ L.removals) :
    m U ≤ routed hn C L hc hK (T:=T) 𝕣 en U ∧ m U ≤ 2 := by
  obtain ⟨_,h,h',h₀⟩ := ok _ hu
  constructor
  · by_cases hr : 𝕣 ∈ U
    · rw [h₀ hr]; exact routed_nn hn C L hc hK 𝕣 en _
    exact h.trans (routed_floor hn C L hc hK 𝕣 en _ hr)
  rcases h' with h|⟨_,h⟩|⟨_,h⟩ <;> linarith only [h]

local notation "Q" => traffic hn C 𝔼 hc hK (T:=T) W 𝕣
local notation "k" => skipped hc d.u

def activeReturn (U : Piece (n+1)) :=
  removedGap (k U) (Grid.excess x U) +
    (rho:ℝ)*(k U)*((gamma:ℝ)*(routed hn C L hc hK (T:=T) 𝕣 en U - m U/2)-claim x m a U)

variable (ok : FinalCredit C L m en) (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem activeReturn_nn {U : Piece (n+1)} (hU : U ∈ members c) (hm : U ∈ L.removals) :
    0 ≤ activeReturn hn C L hc hK (T:=T) en m a U := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  obtain ⟨hi,h2⟩ := mark_bounds hn C L hc hK (T:=T) en m ok hm
  exact (show (0:ℝ) = (gamma:ℝ)*rho*(k U * 0) by ring).trans_le
    (skip_reserve hk he (ok _ hm).1 hi h2 (ha U hm).2
      (mul_nonneg (add_nonneg zero_le_two he) (F_nn he))
      (add_nonneg (sub_nonneg.mpr hi) (mul_nonneg (ok _ hm).1 (F_nn he))))
theorem activated_node {U : Piece (n+1)} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(k U * onGrid d hn Q U) ≤ (gamma:ℝ)*rho*(k U * capQ L 𝕣 U) +
      if U ∈ L.removals then activeReturn hn C L hc hK (T:=T) en m a U else 0 := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  have he := Grid.excess_nn hx hU
  have hg : 0 ≤ (gamma:ℝ)*rho := mul_nonneg gamma_nn (by norm_num [rho])
  unfold onGrid
  split
  · rename_i hu
    let A : (𝔽).Node := ⟨U,hu⟩
    have hcap := traffic_cap hn C 𝔼 hc hK (T := T) W 𝕣 A (empty_prefers C W)
    change Q A ≤ capQ 𝔼 𝕣 U at hcap
    simp only [capQ,empty_removals,notMem_empty,or_false] at hcap
    by_cases hm : U ∈ L.removals
    · have hcut : Q A ≤ (2+Grid.excess x U)*Child.distribution (Grid.excess x U) := by
        refine hcap.trans ?_
        split
        · exact mul_nonneg (add_nonneg zero_le_two he) (F_nn he)
        exact le_rfl
      have hI := active_traffic hn C L hc hK (T:=T) en m («A»:=A) hm ok
      obtain ⟨hi,h2⟩ := mark_bounds hn C L hc hK (T:=T) en m ok hm
      rw [capQ,ite_eq_left (.inr hm),mul_zero,mul_zero,zero_add,ite_eq_left hm]
      exact skip_reserve hk he (ok U hm).1 hi h2 (ha U hm).2 hcut hI
    simp only [hm,↓reduceIte,add_zero,capQ,or_false]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hk) hg
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L 𝕣 (member_info hU).1)))
    (by split
        · exact activeReturn_nn hn C L hc hK en m a ok ha hU (by assumption)
        · exact le_rfl)

theorem activated_skipped :
    (gamma:ℝ)*rho*(∑ A : (𝔽).Node, k A.val * Q A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(k U * capQ L 𝕣 U)) +
    (∑ U ∈ members c ∩ L.removals, activeReturn hn C L hc hK (T:=T) en m a U) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C 𝔼 hc hK W 𝕣 B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ 𝕣) id h)).1
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => activated_node hn C L hc hK en m a ok ha hU


end Reservations.Laminar.HeadSite.Access
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1 Cover Twins
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
  (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W 𝕣
local notation "Y" => localMass hn C 𝔼 hc hK (T := T) W 𝕣
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W 𝕣
local notation "𝔾" => reachedLoss hn C 𝔼 hc hK (T := T) W 𝕣

theorem activation_payment (ok : FinalCredit C L m en) (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1) :
    (gamma:ℝ)*𝔾 + L.sumFinal (noFlow 𝕣) ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(skipped hc d.u U * capQ L 𝕣 U)) +
      (∑ U ∈ members c ∩ L.removals, activeReturn hn C L hc hK (T:=T) en m a U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) 𝕣
  have h₁ := saved_flow hn C L hc hK (T := T) 𝕣 hw
  have h₂ := activated_skipped hn C L hc hK (T := T) en m a ok ha
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) 𝕣) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.activation_payment
