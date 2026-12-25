import Reservations.RegionalCreditScale
import Reservations.ProposalNextRegionalTotal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Choose the best certified regional score under the same tree distribution.
The selected tariff's price change is retained, including at excess 0.4. -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP Laminar Laminar.HeadSite Laminar.HeadSite.Access
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 4400000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : Schedules d hx) (P : d.Region)
local notation "E" => Grid.excess x P.P
local notation "S" => rootFree P.P
local notation "M" => HeadT1.bestSplit L

theorem scheduled_increment (h : eligibleRegion P)
    (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn S)) (r : Stage) :
    (Column.cQ:ℝ)*Stage.retainedIncrement L.regionList hx ν r S hp =
      regionalIncrement L P ν hp r := by
  obtain ⟨he,_,hE,_⟩ := scheduled_P P h
  have eq := Stage.list_image L.regionList (L.scheduled_eligible P h).1
  rw [he] at eq
  change _ = L.tested P.P at eq
  rw [L.tested_eq P h.1] at eq
  rw [Stage.retainedIncrement,Stage.bonusAt,regionalIncrement,HighGrid.fraction,← hE,← eq,
    sum_image Stage.cast_inj.injOn,← mul_assoc]
  refine congrArg (fun z : ℝ => (Column.cQ:ℝ)*HighGrid.fraction E (exitMean x ν S)*z) ?_
  refine sum_congr rfl fun U _ => ?_
  rw [Stage.share_eq,he]
  have means : Stage.prob hx ν S hp U = conditionalMean P hx ν hp (Stage.castShore U) := by
    unfold Stage.prob conditionalMean Stage.labels
    rw [show (S).image Fin.castSucc = P.P from he]
    rfl
  rw [means]
  rfl

def plainOffset :=
  (Column.cQ:ℝ)*((L.localPlan P).componentFee - Stage.plainBill E - L.childToll false P) -
    (L.splitDemand M P - L.splitBill M P)

theorem price_change_offset (lo : 0.4 ≤ E) : HeadT1.priceChange L M P ≤ L.plainOffset P := by
  have hy : (Column.y:ℝ) < E := lt_of_lt_of_le (by norm_num [Column.y]) lo
  rw [plainOffset,Stage.plainBill,ite_eq_right hy.not_ge]
  have toll := HeadPole.toll_plain_le L P
  have room := HeadT1.mixedRoom_ge L P
  unfold splitDemand splitBill HeadT1.priceChange HeadT1.tariffBase HeadPole.headCoeff
  cases (M P) <;> simp only [Stage.Split.penalty,Stage.Split.fraction] <;>
    linarith only [toll,room]

def scaledOffset :=
  Stage.scaledAward L.regionList S - (L.splitDemand M P - L.splitBill M P)

theorem credited_row (plain : Exterior.PanelChart.Endpoints)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P)
    (hp : 0 < ν.probEvent (InducesTreeOn S)) {b : ℝ}
    (paid : b ≤ max (regionalIncrement L P ν hp (Stage.nonmixed E) + L.plainOffset P)
      (L.scaledOffset P)) :
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + P.price*b/(Column.extCost:ℝ)) := by
  obtain ⟨he,hP,hE,hi⟩ := scheduled_P P h
  have el := L.scheduled_eligible P h
  let r := Stage.nonmixed (Exterior.Trees.excess x S)
  have ok : r.allowed (Exterior.Trees.excess x S) := by
    unfold r Stage.nonmixed
    split
    · assumption
    · rename_i he'
      exact ⟨(lt_of_not_ge he').le,hi.le⟩
  have t := Stage.dense_of_bin L.regionList hx ν hν el.1 hP hi hp
    (Stage.testBin_of_endpoints L.regionList hx ν plain hν el.1 hP hi hp)
  have test := Stage.dense_suffices L.regionList hx ν hν el.1 hP hp hi ok t
  have price := Stage.tariff_with_increment L.regionList hx ν hν el hP hp hi
  rw [Stage.list_payment L.regionList el.1,L.scheduled_fee P h,L.scheduled_toll P h,
    mul_add,L.scheduled_increment P h,← hE] at price
  have ext : 0 < (Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have cost : L.splitDemand M P - L.splitBill M P + b ≤
      (Column.extCost:ℝ)*Stage.scoreAt L.regionList hx ν r S hp := by
    rcases le_max_iff.mp paid with base | scaled
    · unfold r
      rw [← hE]
      unfold plainOffset at base
      linarith only [base,price]
    unfold scaledOffset at scaled
    exact (le_sub_iff_add_le'.mp scaled).trans (Stage.scaled_award L.regionList hx ν hν el hP hp hi)
  have row : L.regionList.Row hx lam_nn δ ν (Stage.castShore S)
      (L.mixedAward M P + P.price*b/(Column.extCost:ℝ)) := by
    refine .inr ⟨S,rfl,hP,hi,hp,_,_,_,Stage.threshold_valid L.regionList hx r _ el.1,test,?_⟩
    refine le_trans ?_ (Stage.charge_form L.regionList hx ν hν el.1 hP hp el.2.1 r).le
    rw [he,L.region_price,mixedAward,ite_eq_left h,← mul_div_assoc,← add_div,
      ← mul_add,div_le_iff₀ ext]
    exact (mul_le_mul_of_nonneg_left cost (show 0 ≤ P.price from (d.positive P.level).le)).trans_eq (by ring)
  rw [he] at row
  have changeLam (z : ℝ) (hz : 0 ≤ z) (eq : Λ = z) :
      L.regionList.Row hx hz δ ν P.P (L.mixedAward M P + P.price*b/(Column.extCost:ℝ)) := by
    subst z
    exact row
  rw [← parameters.2.2.1]
  exact changeLam _ lambdaExt_nonneg parameters.1

/-- This lower bound depends only on the scheduled weights, so it can be
used in the contact estimate before the tree law is chosen. -/
def securedPrice :=
  max ((Column.cQ:ℝ)*HighGrid.fraction E (2+E) *
    Stage.secured (L.localPlan P).candidates P.outer
      (fun U => (Stage.nonmixed E).incrementAt (P.outer U)) E + L.plainOffset P)
    (L.scaledOffset P)

theorem secured_row (plain : Exterior.PanelChart.Endpoints)
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : eligibleRegion P) :
    L.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν P.P
      (L.mixedAward M P + P.price*L.securedPrice P/(Column.extCost:ℝ)) := by
  obtain ⟨hp,hm,hb,hp₀,loss⟩ := conditional_sharp L P h.1 h.2 ν hν
  refine L.credited_row P plain ν hν h hp ?_
  rw [securedPrice,regionalIncrement]
  refine max_le_max ?_ le_rfl
  obtain ⟨_,hs,he,hi⟩ := scheduled_P P h
  have he₀ := (Stage.excess_nn hx S hs).trans_eq he.symm
  have hmax := (attachment_interval hx ν hν S hs hi).2.trans_eq (congrArg (2 + ·) he.symm)
  have pos : 0 < exitMean x ν S := by linarith only [he₀,hp₀]
  have frac : HighGrid.fraction E (2+E) ≤ HighGrid.fraction E (exitMean x ν S) :=
    min_le_min le_rfl (div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (by linarith only [h.2])) pos hmax)
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have lower := Stage.secured_le (L.localPlan P).candidates P.outer
    (fun U => (Stage.nonmixed E).incrementAt (P.outer U)) E
    (fun _ _ => Stage.increment_nn _ _) hm hb loss hp₀
  have hn := mul_nonneg hq (HighGrid.fraction_nn h.2.le (by linarith only [he₀] : 0 < 2+E))
  refine add_le_add ((mul_le_mul_of_nonneg_left lower hn).trans ?_) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left frac hq)
    (sum_nonneg fun U hu => mul_nonneg (hm U hu) (Stage.increment_nn _ _))

end Reservations.Bands.Schedules

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Reservations.Exterior.Exchange Reservations.Exterior.Trees
open Reservations.Exterior.Controls.Region (Stage)
set_option maxHeartbeats 6500000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "Ɑ" => jointOpenBill hc hx C ht en m a
local notation "𝕎" => overloadedWall (Nat.succ_pos n) C 𝕃 hc ht (T:=K₀)

/-- The ordinary tariff can improve on the payment used by the high-cell proof. -/
def highRefund (Q : (𝔇).Region) :=
  if 0.4 ≤ Grid.excess x Q.P ∧ ¬𝕎 Q ∧ 0 < Ɑ Q
  then Q.price * (Ɑ Q + ((𝕃).plainOffset Q - HeadT1.priceChange 𝕃 𝕄 Q)) else 0

theorem highRefund_nonneg (Q : (𝔇).Region) : 0 ≤ highRefund hc hx C ht en m a Q := by
  unfold highRefund
  split
  · rename_i h
    exact mul_nonneg ((𝔇).positive Q.level).le
      (add_nonneg h.2.2.le (sub_nonneg.mpr ((𝕃).price_change_offset Q h.1)))
  exact le_rfl

/-- Any negative row may instead be set to zero. Take the best of the
three refunds, since they use the same exterior comparison. -/
def fundedAt (Q : (𝔇).Region) :=
  max (highRefund hc hx C ht en m a Q)
    (max (-((extCost:ℝ)*(𝕃).mixedAward 𝕄 Q))
      (if eligibleRegion Q then Q.price*(𝕃).securedPrice Q else 0))

def remainingTotal := jointOpenTotal hc hx C ht en m a - ∑ Q, fundedAt hc hx C ht en m a Q

theorem fundedAt_nonneg (Q : (𝔇).Region) : 0 ≤ fundedAt hc hx C ht en m a Q :=
  le_max_of_le_left (highRefund_nonneg hc hx C ht en m a Q)

theorem high_funded (Q : (𝔇).Region) (lo : 0.4 ≤ Grid.excess x Q.P) (off : ¬𝕎 Q) :
    Q.price * Ɑ Q ≤ fundedAt hc hx C ht en m a Q := by
  by_cases pos : 0 < Ɑ Q
  · refine le_max_of_le_left ?_
    rw [highRefund,ite_eq_left ⟨lo,off,pos⟩]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sub_nonneg.mpr ((𝕃).price_change_offset Q lo)))
      ((𝔇).positive Q.level).le
  exact (mul_nonpos_of_nonneg_of_nonpos ((𝔇).positive Q.level).le (le_of_not_gt pos)).trans
    (fundedAt_nonneg hc hx C ht en m a Q)

theorem remaining_le_unpriced (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    remainingTotal hc hx C ht en m a ≤ unpricedTotal hc hx C ht en m a := by
  rw [remainingTotal,joint_narrow_eq hc hx C ht en m a ok ha,narrowTotal,unpricedTotal,
    sub_right_comm]
  refine sub_le_sub (sub_le_iff_le_add.mpr ?_) le_rfl
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun Q _ => ?_
  have held := fundedAt_nonneg hc hx C ht en m a Q
  split
  · rename_i hn
    split
    · exact le_add_of_nonneg_right held
    rename_i ho
    rw [zero_add]
    obtain ⟨lo,off⟩ := not_or.mp ho
    exact high_funded hc hx C ht en m a Q (le_of_not_gt lo) (fun h => off h.1)
  simp only [zero_add]
  exact held

theorem regional_exterior (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (plain : Exterior.PanelChart.Endpoints) (mixed : Exterior.MixedChart.Endpoints) :
    (𝕃).mixedScore 𝕄 + (∑ Q, fundedAt hc hx C ht en m a Q)/(extCost:ℝ) +
      (Column.precision:ℝ) ≤
      3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x (𝔇).u := by
  obtain ⟨ν₀⟩ := exists_treeDist_of_inTreePolytope hn (Exterior.Trees.internal_polytope hx)
  obtain ⟨ν,hν⟩ := exists_maxEntropyLimit hn ν₀
  have old := (𝕃).mixed_rows ν hν 𝕄 (HeadT1.best_ok 𝕃)
    ((𝕃).needs_of_both plain mixed ν hν 𝕄 (HeadT1.best_ok 𝕃))
  let award := fun Q => (𝕃).mixedAward 𝕄 Q + fundedAt hc hx C ht en m a Q/(extCost:ℝ)
  have rows (Q : (𝔇).Region) :
      (𝕃).regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) ν Q.P (award Q) := by
    unfold award fundedAt
    rcases max_choice (highRefund hc hx C ht en m a Q)
        (max (-((extCost:ℝ)*(𝕃).mixedAward 𝕄 Q))
          (if eligibleRegion Q then Q.price*(𝕃).securedPrice Q else 0)) with h|h <;> rw [h]
    · unfold highRefund
      split
      · rename_i on
        let r := Stage.nonmixed (Grid.excess x Q.P)
        have nr : r ≠ .combined := by unfold r Stage.nonmixed; split <;> simp
        obtain ⟨el,hp,price⟩ := conditioned_with_change hc hx C ht en m a Q
          on.1 on.2.1 on.2.2 ν hν r nr
        refine (𝕃).credited_row Q plain ν hν el hp (le_max_of_le_left ?_)
        unfold r at price
        linarith only [price]
      simpa only [zero_div,add_zero] using old Q
    rcases max_choice (-((extCost:ℝ)*(𝕃).mixedAward 𝕄 Q))
        (if eligibleRegion Q then Q.price*(𝕃).securedPrice Q else 0) with hh|hh <;> rw [hh]
    · have ext : 0 < (extCost:ℝ) := by
        exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
      exact .inl (by rw [neg_div,mul_div_cancel_left₀ _ ext.ne',add_neg_cancel])
    split
    · exact (𝕃).secured_row Q plain ν hν (by assumption)
    simpa only [zero_div,add_zero] using old Q
  have hcost := tourOpt_le hc ((𝕃).grid_cost hn hc lambdaExt_nonneg
    (show 0 ≤ (Column.delta:ℝ) by norm_num [Column.delta]) (by norm_num [Column.delta])
    ν hν award rows)
  simp only [award,unit,sum_add_distrib,← sum_div] at hcost
  rw [Bands.Schedules.multiplier,mixedScore]
  linarith only [hcost]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.regional_exterior
