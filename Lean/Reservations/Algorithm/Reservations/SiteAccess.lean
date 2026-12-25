import Reservations.SiteRestricted
import Reservations.SiteEnabled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Interior directions activated by a designated source
For an activated pair the source contributes its actual incoming
volume to the other endpoint. All other interior directions are
deleted with their spent mass reserved at the receiving endpoint.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (en : Piece n → Prop)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C

def withoutPair (U : Piece n) := U ∈ L.removals ∧ (root ∈ U ∨ ¬en U)
def grant := atChild C (fun _ V => V ∈ L.removals ∧ root ∉ V ∧ en V)
def support (U : Piece n) := outbound C L U + grant C L root en U

theorem grant_nn (U : Piece n) : 0 ≤ grant C L root en U := by
  unfold grant atChild
  exact sum_nonneg fun j _ => edge_nn U hx (𝔸 j) _

theorem support_floor (U : Piece n) : 0 ≤ support C L root en U :=
  add_nonneg (outgoing_floor C L _) (grant_nn C L root en _)

theorem support_rows (U : Piece n) :
    support C L root en U =
      ∑ r : HeadTripod.Rows C, if destination C r = U ∧ ¬withoutPair L root en (source C r) then
        volume (𝔸 r.1) else 0 := by
  have he : grant C L root en U =
      ∑ r : HeadTripod.Rows C, if destination C r = U ∧ source C r ∈ L.removals ∧
        root ∉ source C r ∧ en (source C r) then volume (𝔸 r.1) else 0 := by
    rw [grant,atChild,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool,add_comm]
    simp [edgeCredit,destination,source,sideOf]
    split_ifs <;> rfl
  rw [support,he,outbound_rows,← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  by_cases hm : source C r ∈ L.removals <;> simp [hm,withoutPair]
def interior (U : Piece n) :=
  ∑ r : HeadTripod.Rows C, if destination C r = U ∧ withoutPair L root en (source C r) then
    spent hn C L hc hK (T := T) root r else 0

def routed (U : Piece n) :=
  if root ∈ U then 0 else support C L root en U + interior hn C L hc hK (T := T) root en U

theorem routed_floor (U : Piece n) (hu : root ∉ U) :
    support C L root en U ≤ routed hn C L hc hK (T := T) root en U := by
  rw [routed,ite_eq_right hu]
  refine le_add_of_nonneg_right (sum_nonneg fun r _ => ?_)
  split
  · exact spent_nn hn C L hc hK root r
  exact le_rfl

theorem routed_nn (U : Piece n) : 0 ≤ routed hn C L hc hK (T := T) root en U := by
  by_cases hr : root ∈ U
  · rw [routed,ite_eq_left hr]
  exact (support_floor C L root en U).trans (routed_floor hn C L hc hK root en U hr)

theorem routed_traffic {A : (𝔽).Node} (ha : A.val ∈ L.removals) :
    traffic hn C 𝔼 hc hK (T := T) W root A ≤ routed hn C L hc hK (T := T) root en A.val := by
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : root ∈ A.val ∨ ∃ v, A.val = {v}
  · rw [(zero_node hn C 𝔼 hc hK (T := T) W root A hs).1]
    exact routed_nn hn C L hc hK root en _
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv (fun h => hs (.inr ⟨v,h⟩))
  have he : traffic hn C 𝔼 hc hK (T := T) W root A =
      ∑ r : HeadTripod.Rows C, if Cleared C root r.1 then 0 else
        enters hn C 𝔼 hc hK (T := T) W root r.1 r.2 A := by
    rw [traffic,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by by_cases h : Cleared C root j <;> simp [h]
  rw [he,routed,ite_eq_right (fun h => hs (.inl h)),support_rows,interior,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases hm : withoutPair L root en (source C r)
  · simpa only [hm,not_true_eq_false,and_false,ite_false,zero_add,and_true] using
      enters_spent hn C L hc hK (T:=T) root ha ⟨B,hb⟩ r
  simp only [hm,not_false_eq_true,and_false,ite_false,add_zero,and_true]
  split
  · split
    · exact volume_nn hx _
    exact le_rfl
  rename_i hcl
  have hw := site_prefers C L hc hK (T:=T) root
  have h := (enters_le hn C 𝔼 hc hK (T:=T) W root r.1 r.2 A hcl ⟨B,hb⟩).trans
    (start_bound hn C L hc hK W hw ha r.1 r.2)
  exact h.trans (mul_le_of_le_one_right (by split; exacts [volume_nn hx _,le_rfl]) (F_le _))

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.routed_traffic

namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1 HeadPole Column
set_option maxHeartbeats 4600000
set_option maxRecDepth 5800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (en : Piece n → Prop)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "ℓ" => lost hn C 𝔼 hc hK (T := T) W root
local notation "𝔸" => adjOf C
variable (P : d.Region)
local notation "A" => regionNode hn P
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "κ" => site_rowTake hn C L hc hK (T:=T) root P
local notation "M" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) root P
local notation "𝕍" => HeadTripod.remaining L P

def restricted : HeadTripod.Cell (HeadTripod.Rows C) (Fin P.children.card) :=
  { 𝕄 with
    live := univ.filter (fun r => ¬withoutPair L root en (source C r))
    nonneg := fun r _ => (𝕄).nonneg r (mem_univ _)
    row := fun r _ => (𝕄).row r (mem_univ _)
    col := fun v hv => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun r hr _ => (𝕄).nonneg r hr v hv)).trans ((𝕄).col v hv)
    keep_nn := fun r _ => (𝕄).keep_nn r (mem_univ _)
    keep := fun r _ => (𝕄).keep r (mem_univ _) }

local notation "ℛ" => restricted hn C L hc hK (T:=T) root en P

theorem restricted_mass (ha : P.P ∈ L.removals) :
    (∑ r ∈ (ℛ).live, (ℛ).mass r) ≤ support C L root en P.P := by
  change (∑ r ∈ univ.filter (fun r => ¬withoutPair L root en (source C r)),
    ∑ v ∈ 𝕍, J r (P.kid v)/F) ≤ _
  rw [sum_filter,support_rows]
  refine sum_le_sum fun r _ => ?_
  rw [← sum_div,rem_sum L P (J r)]
  by_cases h : withoutPair L root en (source C r)
  · simp [h]
  simp only [h,not_false_eq_true,and_true,ite_true]
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with h0|h0
  · rw [← h0,div_zero]
    split; exacts [volume_nn hx _,le_rfl]
  exact (div_le_iff₀ h0).mpr ((share_whole hn C L hc hK root P r).trans
    (share_cap hn C L hc hK root P ha r))

theorem restricted_delta (ha : P.P ∈ L.removals) :
    site_secondCost hn C L hc hK (T:=T) W root P ≤
      F*(ℛ).loss + interior hn C L hc hK (T:=T) root en P.P := by
  rw [site_loss_eq]
  let f (r : HeadTripod.Rows C) := (∑ v ∈ 𝕍, J r (P.kid v)/F) - κ r/F
  change F*(∑ r, f r) ≤ F*(∑ r ∈ univ.filter (fun r => ¬withoutPair L root en (source C r)), f r) + _
  rw [sum_filter,mul_sum,mul_sum,interior,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  by_cases h : withoutPair L root en (source C r)
  swap
  · simp [h]
  simp only [h,not_true_eq_false,ite_false,mul_zero,zero_add,and_true]
  unfold f
  rw [← sum_div,rem_sum L P (J r),← sub_div]
  by_cases hF : F = 0
  · rw [hF,zero_mul]
    split; exacts [spent_nn hn C L hc hK root r,le_rfl]
  rw [mul_div_cancel₀ _ hF]
  exact (sub_le_sub (share_whole hn C L hc hK root P r) le_rfl).trans
    (share_spent hn C L hc hK root P ha r)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.restricted_delta
#print axioms Reservations.Laminar.HeadSite.Access.restricted_mass
end

/-!
# Pricing only the retained rows
The credit for an incoming direction is supplied by rows from final
neighbors. Interior rows use the value spent by their entire chains.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 5100000
set_option maxRecDepth 5500

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "𝕄" => restricted hn C L hc hK (T := T) 𝕣 en P
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W 𝕣 P
local notation "J" => site_rowShare hn C L hc hK (T := T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P
local notation "𝔻" => site_secondCost hn C L hc hK (T := T) W 𝕣 P
local notation "E" => Grid.excess x P.P


local notation "ℤ" => routed hn C L hc hK (T:=T) 𝕣 en

theorem routed_first (ha : P.P ∈ L.removals) :
    𝔻 ≤ ℤ P.P := by
  by_cases hr : 𝕣 ∈ P.P
  · rw [root_zero hn C L hc hK P hr]
    exact routed_nn hn C L hc hK 𝕣 en _
  have hm := (𝕄).total (support C L 𝕣 en P.P) (restricted_mass hn C L hc hK 𝕣 en P ha)
  have h0 : 0 ≤ ∑ i ∈ (𝕄).live, (𝕄).kept i := sum_nonneg (𝕄).keep_nn
  rw [routed,ite_eq_right hr]
  refine (restricted_delta hn C L hc hK 𝕣 en P ha).trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right h0).trans hm)
    (F_nn (parent_excess_nn P hx))).trans
      (mul_le_of_le_one_left (support_floor C L 𝕣 en _) (F_le _))

theorem routed_ordinary (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ support C L 𝕣 en P.P) (hi : ordinaryRange E m) :
    𝔻 ≤ ℤ P.P - m/2 + F*((𝕄).extraDebit (poleFee P))/2 := by
  have h := (𝕄).ordinary_part (restricted_mass hn C L hc hK 𝕣 en P ha) hm (range_ordinary hi)
  have hh := (𝕄).fee_le_extra (poleFee P) (fun u _ => poleFee_nn P hx u)
  have hf := F_nn (parent_excess_nn P hx)
  have hn' : 0 ≤ support C L 𝕣 en P.P - m/2 := by linarith only [hm,support_floor C L 𝕣 en P.P]
  rw [routed,ite_eq_right hr]
  linarith only [mul_le_mul_of_nonneg_left h hf,mul_le_mul_of_nonneg_left hh hf,
    mul_le_of_le_one_left hn' (F_le E),restricted_delta hn C L hc hK (T:=T) 𝕣 en P ha]
theorem routed_full (ha : P.P ∈ L.removals) :
    siteDelta hn C L hc hK (T := T) P ≤ headCoeff * ℤ P.P - savings L P := by
  unfold siteDelta
  linarith only [mul_le_mul_of_nonneg_left (routed_first hn C L hc hK (T := T) en P ha)
    head_nn,localExtra_sum L P,best_nonpos L P]

theorem routed_half (hr : 𝕣 ∉ P.P) (ha : P.P ∈ L.removals)
    {m : ℝ} (hm : m ≤ support C L 𝕣 en P.P) (hi : ordinaryRange E m) :
    siteDelta hn C L hc hK (T := T) P ≤
      headCoeff * (ℤ P.P - m/2) + halfExtra E - savings L P := by
  have ht := best_half L P hr ha (half_range hi)
  have h := mul_le_mul_of_nonneg_left
    (routed_ordinary hn C L hc hK (T := T) en P hr ha hm hi) head_nn
  have hd := site_extra hn C L hc hK (T := T) P
  rw [show (𝕄).extraDebit (poleFee P) = (site_lossCell hn C L hc hK (T:=T) 𝕣 P).extraDebit (poleFee P) by rfl] at h
  have hle := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (candidateD_nn L P) (F_le E)) head_nn
  unfold siteDelta halfExtra
  linarith only [ht,h,hd,hle,localExtra_sum L P]


end Reservations.Laminar.HeadSite.Access

#print axioms Reservations.Laminar.HeadSite.Access.routed_half
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1
open scoped Classical
set_option maxHeartbeats 4300000
set_option maxRecDepth 5200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (en : Piece n → Prop)
local notation "W" => siteWeights C L hc hK (T:=T) root
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "Q" => traffic hn C 𝔼 hc hK (T := T) W root
local notation "k" => skipped hc d.u

def routedReturn (U : Piece n) :=
  removedGap (k U) (Grid.excess x U) + (gamma:ℝ)*rho*(k U)*(routed hn C L hc hK (T:=T) root en U/2)

theorem routedReturn_nn {U : Piece n} (hU : U ∈ members c) :
    0 ≤ routedReturn hn C L hc hK (T:=T) root en U := by
  have hk := (prices_nn hc (shift_ok d) hU).2.2.1
  exact add_nonneg (removed_gap_nn hk (Grid.excess_nn hx hU))
    (mul_nonneg (mul_nonneg (mul_nonneg gamma_nn (by norm_num [rho])) hk)
      (div_nonneg (routed_nn hn C L hc hK (T:=T) root en U) zero_le_two))

theorem routed_node {U : Piece n} (hU : U ∈ members c) :
    (gamma:ℝ)*rho*(k U * onGrid d hn Q U) ≤ (gamma:ℝ)*rho*(k U * capQ L root U) +
      if U ∈ L.removals then routedReturn hn C L hc hK (T:=T) root en U else 0 := by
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
      have hI := routed_traffic hn C L hc hK (T:=T) root en («A»:=A) hm
      rw [capQ,ite_eq_left (.inr hm),mul_zero,mul_zero,zero_add,ite_eq_left hm]
      exact removed_skip hk he hcut hI
    simp only [hm,↓reduceIte,add_zero,capQ,or_false]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hk) hg
  rw [mul_zero,mul_zero]
  exact add_nonneg (mul_nonneg hg (mul_nonneg hk (capQ_nn L root (member_info hU).1)))
    (by split; exacts [routedReturn_nn hn C L hc hK root en hU,le_rfl])

theorem routed_skipped :
    (gamma:ℝ)*rho*(∑ A : (𝔽).Node, k A.val * Q A) ≤
    (∑ U ∈ members c, (gamma:ℝ)*rho*(k U * capQ L root U)) +
    (∑ U ∈ members c ∩ L.removals, routedReturn hn C L hc hK (T:=T) root en U) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C 𝔼 hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).1
  rw [sum_grid hn hc _ _ hz,mul_sum,← filter_mem_eq_inter,sum_filter,← sum_add_distrib]
  exact sum_le_sum fun U hU => routed_node hn C L hc hK root en hU


end Reservations.Laminar.HeadSite.Access
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadT1 Cover Twins
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (en : Piece n → Prop)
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
      (∑ U ∈ members c ∩ L.removals, routedReturn hn C L hc hK (T:=T) root en U) +
      contCoeff * L.sumFinal (fun P U => P.outer U *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))) := by
  have hw := site_prefers C L hc hK (T := T) root
  have h₁ := saved_flow hn C L hc hK (T := T) root hw
  have h₂ := routed_skipped hn C L hc hK (T := T) root en
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc hK (T := T) root) head_nn
  rw [reachedLoss_nodes]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.routed_payment
