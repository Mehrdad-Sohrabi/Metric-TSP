import Reservations.WallMiddleWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The exterior comparison may discard a negative award. Two poles of
mass above one are not candidates, so the remaining component fees use
only the mass off these poles. This pays the capped-return branch. -/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open Exterior.Controls.Region (Stage phiBill φ phi_eq)
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "D" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "E" => Grid.excess x P.P
local notation "M" => bestSplit L
local notation "Q" => L.localPlan P

theorem poles_outside_fee {v w : Fin P.children.card}
    (ne : v ≠ w) (hv : v ∈ HeadTripod.remaining L P) (hw : w ∈ HeadTripod.remaining L P)
    (bv : 1 < P.outer (P.kid v)) (bw : 1 < P.outer (P.kid w)) :
    (Q).componentFee + P.outer (P.kid v) + P.outer (P.kid w) ≤ 2 + E := by
  have fee : (Q).componentFee ≤ ∑ U ∈ (Q).candidates, P.outer U :=
    sum_le_sum fun _ _ => min_le_left _ _
  have hv' : P.kid v ∉ (Q).candidates := fun h => bv.le.not_gt (mem_filter.mp h).2.2.2
  have hw' : P.kid w ∉ (Q).candidates := fun h => bw.le.not_gt (mem_filter.mp h).2.2.2
  have hd := P.kid_inj.ne ne
  have sub : insert (P.kid v) (insert (P.kid w) (Q).candidates) ⊆ (Q).final :=
    insert_subset (rem_child L P hv) (insert_subset (rem_child L P hw) (filter_subset _ _))
  have h := (sum_le_sum_of_subset_of_nonneg (f:=P.outer) sub
    (fun U _ _ => P.outer_nn hx U)).trans (final_outer L P)
  rw [sum_insert (by simp [hd,hv']),sum_insert hw'] at h
  linarith only [h,fee]

theorem zero_award_change (hr : 𝕣 ∉ P.P) (hi : E < 0.4) :
    priceChange L (M) P - (L.splitBill (M) P - L.splitDemand (M) P) ≤
      (cQ:ℝ)*(Q).componentFee - mixedRoom L P.P := by
  have pos : 0 ≤ (cQ:ℝ) * L.childToll false P :=
    mul_nonneg (by norm_num [cQ]) (L.toll_nonneg P ⟨hr,hi.trans (by norm_num)⟩)
  have bigger := toll_plain_le L P
  unfold priceChange tariffBase Bands.Schedules.splitBill Bands.Schedules.splitDemand headCoeff
  cases (M) P <;> simp only [Stage.Split.penalty,Stage.Split.fraction] <;>
    linarith only [pos,bigger]

theorem tiny_fee_paid (hr : 𝕣 ∉ P.P) (lo : (y:ℝ) < E) (hi : E < 0.299)
    {v w : Fin P.children.card} (vw : v ≠ w) (hv : v ∈ (D).rem) (hw : w ∈ (D).rem)
    (bv : 1.11 < (D).b v) (bw : 1.11 < (D).b w)
    (positive : 0 < gross_parentGap hn C L hc hK (T:=T) P) :
    gross_parentGap hn C L hc hK (T:=T) P ≤
      headCoeff * 0.7115 + (L.splitBill (M) P - L.splitDemand (M) P) := by
  have he := (by norm_num [y] : (0.282:ℝ) < y).trans lo
  have he' : E < 0.4 := hi.trans (by norm_num)
  have fee := poles_outside_fee L P vw hv hw
    ((by norm_num : (1:ℝ) < 1.11).trans bv) ((by norm_num : (1:ℝ) < 1.11).trans bw)
  change (Q).componentFee + (D).b v + (D).b w ≤ _ at fee
  have tiny : (Q).componentFee ≤ 0.079 := by linarith only [fee,bv,bw,hi]
  have cap := ((D).fixed hv).trans ((D).away_cut (singleton_subset_iff.mpr hv))
  rw [sum_singleton] at cap
  change (D).loss ≤ 2+E-(D).b v at cap
  have bound : (D).loss - parentRate E ≤ 0.80 := by
    rw [parent_middle lo he']
    linarith only [cap,bv,he]
  have rate : 0.17 ≤ phiBill E := by
    rw [phiBill,ite_eq_right (by linarith only [he] : ¬E ≤ 0.020),
      ite_eq_right lo.not_ge,ite_eq_left (hi.le.trans (by norm_num : (0.299:ℝ) ≤ 1))]
    apply le_max_of_le_left
    rw [←phi_eq]
    norm_num [Column.phi]
    linarith only [he]
  have cq : 0 ≤ (cQ:ℝ) := by norm_num [cQ]
  have budget : headCoeff ≤ (cQ:ℝ) := by norm_num [headCoeff,mu,gamma,J,t,p,rho,cQ]
  have hd : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left (by linarith only [he])]
  rw [gross_parentGap,max_eq_right ((lt_max_iff.mp positive).resolve_left (lt_irrefl _)).le,
    siteDelta,site_loss_eq,hd,one_mul]
  linarith only [localExtra_sum L P,zero_award_change L P hr he',mixedRoom_ge L P,
    mul_le_mul_of_nonneg_left bound head_nn,mul_le_mul_of_nonneg_left tiny cq,
    mul_le_mul_of_nonneg_left rate cq,budget,cq]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.tiny_fee_paid
