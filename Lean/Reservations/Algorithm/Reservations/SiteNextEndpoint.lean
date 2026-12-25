import Reservations.SpokeAdvanceBestPrice
import Reservations.WallPriceChoice
import Reservations.WallLowSettlement
import Reservations.RegionalCreditCheap
import Reservations.SpokeAdvanceCheapCover
import Reservations.SpokeAdvanceCheapPrice
import Reservations.SpokeAdvanceEarlyPrice
import Reservations.RegionalCreditUpperLocal
import Reservations.RegionalCreditSites
import Reservations.SiteNextImproved
import Reservations.RegionalCreditQuote
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Joint comparison after the final-edge refunds -/
noncomputable section
namespace Reservations.Manuscript
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 370000
set_option maxRecDepth 10800

section Quotes
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)}
    (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)

def exteriorBase (L : d.Schedules hx) :=
  L.mixedScore (HeadT1.bestSplit L) - (Collection.extMultiplier:ℝ)*missingMass c x d.u

def exteriorCredit (L : d.Schedules hx) (β : ℝ) :=
  (3/2 - β - exteriorBase L) * (extCost:ℝ)

/-- §15 evaluates both alternatives at the target price. No tour attaining
this price is assumed. The credit for the difference is transferred in
`transfer_at_target`. -/
def ContactPaid (H D₀ residual cost : ℝ) : Prop :=
  cost - (Reservations.Directed.childRoom hc L + exteriorCredit L uniform) +
    earnings rx W ≤ sharedAllowance W hc H D₀ uniform + shiftRoom H D₀ residual

def ContactComparison (H D₀ residual bound direct : ℝ) (available : ℝ → Prop) : Prop :=
  ¬ContactPaid W hc rx H D₀ residual bound →
    ∃ r, available r ∧ ContactPaid W hc rx H D₀ residual (min bound direct - r)

theorem contact_choice {H D₀ residual bound direct surplus : ℝ} {available : ℝ → Prop}
    (base : available 0)
    (paid : ContactComparison W hc rx H D₀ residual (bound - surplus) (direct - surplus) available) :
    ∃ r, available r ∧
      min bound direct - (Reservations.Directed.childRoom hc L + exteriorCredit L (tourOpt c) + r + surplus) +
        earnings rx W ≤ sharedAllowance W hc H D₀ uniform + shiftRoom H D₀ residual +
          (extCost:ℝ)*(tourOpt c-uniform) := by
  have eq : exteriorCredit L uniform = exteriorCredit L (tourOpt c) +
      (extCost:ℝ)*(tourOpt c-uniform) := by unfold exteriorCredit; ring
  by_cases ok : ContactPaid W hc rx H D₀ residual (bound - surplus)
  · refine ⟨0,base,?_⟩
    unfold ContactPaid at ok
    linarith only [eq,ok,min_le_left bound direct]
  obtain ⟨r,hr,h⟩ := paid ok
  refine ⟨r,hr,?_⟩
  have diff : min (bound - surplus) (direct - surplus) = min bound direct - surplus := by
    rcases le_total bound direct with le|le
    · rw [min_eq_left (sub_le_sub le le_rfl),min_eq_left le]
    rw [min_eq_right (sub_le_sub le le_rfl),min_eq_right le]
  unfold ContactPaid at h
  rw [diff] at h
  linarith only [eq,h]

theorem exteriorCredit_bound {β : ℝ} (L : d.Schedules hx) (h : tourOpt c ≤ β) :
    L.mixedScore (HeadT1.bestSplit L) + exteriorCredit L β/(extCost:ℝ) + (Column.precision:ℝ) ≤
      3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x d.u := by
  have pos : 0 < (extCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  rw [exteriorCredit,mul_div_cancel_right₀ _ pos.ne',exteriorBase]
  linarith only [h]

/-- After paying for spokes, both signs of the window balance leave
a nonnegative amount for the uncovered sites. -/
def postSpokeRoom :=
  3.30 * (priceSlack W - L.joint hc) + 1.04 * max 0 (windowBalance L hc) +
    PairBudget.M * (max 0 (windowBalance L hc) - windowBalance L hc)

include hT in
theorem postSpokeRoom_nonneg : 0 ≤ postSpokeRoom W hc := by
  have hm : 0 ≤ PairBudget.M := by norm_num [PairBudget.M,Column.P]
  exact add_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (joint_le_slack W hc hT)))
    (mul_nonneg (by norm_num) (le_max_left _ _)))
    (mul_nonneg hm (sub_nonneg.mpr (le_max_right _ _)))

/-- Keep the entire allowance at the target price, including any
unused part of the skipped-tree, spoke, exterior and shift budgets. -/
def extraRoom (saving : ℝ) :=
  let g := metricData (by omega) hc hx unit ht
  sharedAllowance W hc (g.H d.u) (g.D d.u) uniform +
    shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u) +
    Reservations.Directed.childRoom hc L + exteriorCredit L uniform - earnings rx W -
    (14.55 * W.bonus + 21.85 * tourRoom W + postSpokeRoom W hc + 18.55 * Early.Concentration.credit L + saving)

set_option maxHeartbeats 3000000 in
include full hT in
theorem extraRoom_nonneg {saving : ℝ}
    (shift : let g := metricData (by omega) hc hx unit ht
      0 ≤ shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u))
    (low : uniform < tourOpt c)
    (external : L.mixedScore (HeadT1.bestSplit L) + saving/(extCost:ℝ) + (Column.precision:ℝ) ≤
        3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x d.u) :
    0 ≤ extraRoom W hc rx hn unit ht saving := by
  let g := metricData (by omega) hc hx unit ht
  have pos : 0 < (extCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  have h : saving ≤ exteriorCredit L uniform := by
    rw [exteriorCredit,←div_le_iff₀ pos,exteriorBase]
    linarith only [external,low]
  have positive : totalScore W hc (g.H d.u) ≤ 3/2+g.D d.u-uniform := by
    linarith only [total_score_le W (by omega) hc unit ht,low]
  have connector : (baseline W (g.H d.u)).full + (priceSlack W + W.bonus + tourRoom W) ≤
      3/2+g.D d.u-uniform := (tourRoom_eq W hc hT hn unit ht).le.trans (sub_le_sub_left low.le _)
  have spokes := tourOpt_le hc (concentration_tour W hc rx full hT (by omega) unit ht)
  have room := shared_after_spokes W hc (g.H d.u) (g.D d.u) uniform
    (offer:=tourRoom W) (earnings:=earnings rx W + 18.55 * Early.Concentration.credit L)
    (child:=Reservations.Directed.childRoom hc L) positive connector
  have paid := room (by
    rw [show earnings rx W + 18.55 * Early.Concentration.credit L -
        (18.55 * (priceSlack W - L.joint hc) + Reservations.Directed.childRoom hc L) =
      earnings rx W - (18.55 * (priceSlack W - L.joint hc - Early.Concentration.credit L) +
        Reservations.Directed.childRoom hc L) by ring]
    linarith only [spokes,low])
  unfold extraRoom postSpokeRoom
  dsimp only at shift ⊢
  dsimp only [g] at paid
  linarith only [shift,h,paid]

variable {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {t l w : Fin L.m → ℝ}
    (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)

def pendingSite (i : Fin L.m) : Prop :=
  (L.trial i).z < (k0:ℝ) ∧ L.Principal i ∧
    farClass L i ∧ Early.Split L i ∧
      0.05 ≤ W.pairPrice i ∧ W.balance i < L.price i * 0.00319

/-- Retain the signed totals. Only positive costs require a case analysis. -/
def UnfundedSites (extra : ℝ) (pay : Fin L.m → ℝ) (regional : ℝ) : Prop :=
  ∀ S r, Packed W rx H far full S r →
    extra + postSpokeRoom W hc + (21.85*tourRoom W - r*offerGain W) +
      (∑ i ∈ S, 18.55 * Early.funds L i) + (∑ i ∈ S, sideReceipt L i) +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i ∈ Sᶜ, max 0 (-pay i)) <
    remainingSites W pay ((Sᶜ).filter (pendingSite W)) +
      regional

private theorem UnfundedSites.screen {extra gap saved debt screened : ℝ} {pay : Fin L.m → ℝ}
    (best : UnfundedSites W hc rx full H far (extra + gap + saved) pay debt)
    (compare : debt - saved - gap ≤ screened) :
    UnfundedSites W hc rx full H far extra pay screened := by
  intro S r packed
  linarith only [compare, best S r packed]

private theorem signed_total {ι : Type*} (A : Finset ι) (f : ι → ℝ) (p : ι → Prop)
    (support : ∀ i, 0 < f i → p i) :
    (∑ i ∈ A.filter p, max 0 (f i)) = (∑ i ∈ A, f i) + (∑ i ∈ A, max 0 (-f i)) := by
  rw [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_or_ge 0 (f i) with hi|hi
  · rw [ite_eq_left (support i hi),max_eq_right hi.le,max_eq_left (neg_nonpos.mpr hi.le),add_zero]
  rw [max_eq_left hi,max_eq_right (neg_nonneg.mpr hi),add_neg_cancel,ite_self]

/- Keep the entire saving when the physical cost is below the regional
bound. Both prices use the same placement and the same extra edges. -/
set_option maxHeartbeats 3000000 in
include hT in
theorem comparison_of_shortage {saving total direct spare : ℝ} {available : ℝ → Prop}
    {pay : Fin L.m → ℝ} {debt : d.Region → ℝ}
    (cost : total - saving + spare ≤ (∑ i, pay i) + 18.55 * Early.credit L +
      14.55 * W.bonus + (∑ P, debt P) -
      firstReturns hc d (HeadSite.childReturn L) - (poleCost:ℝ)*precision)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i ≤ netBill rx H far W i)
    (splits : ∀ A : Finset (Fin L.m),
      let U := A.filter (pendingSite W)
      (∑ i ∈ U, max 0 (pay i)) ≤
        remainingSites W pay U + 18.55 * (Early.Concentration.credit L - Early.credit L))
    (sites : ∀ i, 0 < pay i → pendingSite W i)
    (settle : (∀ r, available r → UnfundedSites W hc rx full H far
      (extraRoom W hc rx hn unit ht saving + spare + (total - min total direct) + r) pay (∑ P, debt P)) →
      let g := metricData (by omega) hc hx unit ht
      ContactComparison W hc rx (g.H d.u) (g.D d.u) (g.residual d.u) total direct available) :
    let g := metricData (by omega) hc hx unit ht
    ContactComparison W hc rx (g.H d.u) (g.D d.u) (g.residual d.u) total direct available := by
  intro g fail
  by_contra not_closed
  refine not_closed (settle ?_ fail)
  intro rebate admissible S r pass
  by_contra! funded
  refine not_closed ⟨rebate,admissible,?_⟩
  unfold ContactPaid
  have rows := (sum_le_sum (s:=S) fun i _ => covered i).trans (Packed.bound hc hT pass)
  rw [sum_add_distrib,sum_add_distrib] at rows
  have already := splits Sᶜ
  dsimp only at already
  rw [signed_total _ pay _ sites] at already
  have split := sum_add_sum_compl S pay
  unfold extraRoom at funded
  dsimp only at funded
  dsimp only [g]
  linarith only [rows,split,funded,cost,already]

end Quotes

def ImprovedConstruction : Prop :=
  ∀ {n : ℕ} (hn : 2 ≤ n) (c x : Vec (n+1))
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1)), RationalData c → ∀ rx : RationalData x, (∀ e, 0 < x e) →
    ∀ (unit : lpCost c x = 1) (K₀ : Finset (Label (n+1))) (ht : IsKruskal (-c) K₀),
    1-(Column.margin:ℝ) < ∑ e ∈ K₀, c e →
    Regional.NoLargeFamily (n+1) c x (Column.margin:ℝ) →
    let g := (metricData (by omega) hc hx unit ht).shifts
    ∀ (s : ℚ) (hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)), (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ K₀, c e) →
      let D := ProjectionBound.band c x s hs
      let L := provided D hx
      let m := metricData (by omega) hc hx unit ht
      (∀ i, 0 < (L.trial i).x) → ∀ full : ∀ R, (L.localPlan R).Full,
      L.exteriorTest < (Column.margin:ℝ) →
      L.middleMass < 1/128 →
      L.directScore < (Column.margin:ℝ) →
      L.candidateFee < 0.00254 + 3*regionCost hc x (Fin.last n) s →
      SiteTest.floorTotal L < (Column.margin:ℝ) + (SiteTest.rate*m.H s+m.D s) →
      ∀ T, ∀ hT : Bands.Greedy L.priorityKey T, ∀ W : Realized L T,
        totalScore W hc (m.H s) < (Column.margin:ℝ) + m.D s →
        ∀ p : Fin L.m → ℝ, MediumDirections L p →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) →
        ∀ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) →
        ∀ t : Fin L.m → ℝ, HighDirections L t →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) →
        ∀ l : Fin L.m → ℝ, CountDirections L rx l →
        (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
          countedSiteCost L rx p q t l i) →

        ∀ w, WitnessDirections L w → SecondaryPaid L rx w →
        let Z := fundedRequests L p q t l w

        ∀ (far : Fin L.m → ℝ) (H : Z.Selection), FarDirections L far →
          let B := Cheap.plan L rx
          ∀ (C : ChildTrees D) (E : H.plan.Placed C),
          H.LowAdditional C (B.far far) B.inc (B.en rx) (B.pair rx) →
          pairFound L C (B.en rx) (B.pair rx) →
          ReverseCover L C → (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) →

          let total := (∑ i, Discount.rest rx W (revisedPrice rx H E far B) i) +
            Initial.Access.gross_revisedRemainder hc hx C ht Z B.inc (B.en rx) (B.pair rx) rx -
            atSites L (siteMargin L (countedSiteCost L rx p q t l))
          let saving := ∑ Q, Initial.Access.fundedAt hc hx C ht (extraEnabled L (B.en rx))
            (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) Q
          let due := Initial.Access.adjustedDue rx hx C H E W far
          let debt := Initial.Access.regionBalance hc hx C ht (extraEnabled L (B.en rx))
            (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx))
          let pending := Initial.Access.LowWalls.settledRegion hc hx C ht (extraEnabled L (B.en rx))
            (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx))
          let mass := Z.extraAt (B.pair rx) B.inc
          let rates := rateMap (L:=L) (revisedRate L rx)
          let surplus := ∑ i, Cheap.take L i
          let net := total - surplus
          let directCost := physicalTotal hc hx C ht W rx H E (B.far far) (B.en rx) uniform - surplus
          let extra := extraRoom W hc rx hn unit ht saving
          let gap := net - min net directCost
          let active := extraEnabled L (B.en rx)
          let spare := Initial.Access.siteSlack hc hx C ht active mass rates
          let wallRule := Laminar.HeadSite.Access.pairOnCut (T:=K₀) (Nat.succ_pos n) C L hc ht
          let extraCost := Laminar.ChainWalls.paidExtra (T:=K₀) (Nat.succ_pos n) C L hc ht active
          let bonus := ∑ Q : D.Region, Q.price *
            Initial.Access.LowWalls.thresholdBonus hc hx C ht active mass rates Q wallRule
          let room := extra + spare + gap
          let screened := wallCost hc hx C ht H (B.far far) (B.en rx) mass rates gap
          let available := HeadRebate hc L ht C
            (Initial.Access.extraCharge hc hx C ht H (B.far far) (B.en rx) (tourOpt c))
          uniform < tourOpt c → 0 ≤ extra → 0 ≤ spare →
          (gamma:ℝ)*extraCost + (poleCost:ℝ)*(tourOpt c-uniform) + bonus ≤ gap + spare →
          (∀ P, 0 < debt P → pending P) →
          (∀ r, available r → UnfundedSites W hc rx full H far (room + r) due (∑ P, debt P)) →
          -- wallCost has already deducted the physical price difference.
          UnfundedSites W hc rx full H far (extra + spare) due screened →
          ContactComparison W hc rx (m.H s) (m.D s) (m.residual s) net directCost available

set_option maxHeartbeats 9500000 in
theorem joint_of_improved (pay : ImprovedConstruction) : JointConstruction := by
  intro n hn c x hc hx rc rx pos unit K₀ ht tight reg g s hs event good D L m hpos full
    test middle direct fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay
    w hw ws Z far H hfar
  let B := Cheap.plan L rx
  refine ⟨B,Cheap.valid H hq hw,∑ i, Cheap.take L i,
    sum_nonneg (fun i _ => Cheap.take_nonneg L i),Cheap.cover H hfar hdir hl hw hq,?_⟩
  intro C E hadd hpair reversed directions narrow
  have low : uniform < tourOpt c := by unfold uniform; linarith only [narrow]
  have hP :=
    pay hn c x hc hx rc rx pos unit K₀ ht tight reg s hs event good hpos full test middle direct
      fee site T hT W small p hp sitepay q hq lowpay t hdir highpay l hl netpay w hw ws far H hfar
      C E hadd hpair reversed directions low
  have valid := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) hadd hpair
  have hr : rateAllowed (L:=L) (revisedRate L rx) := fun i {U} _ => revised_range L rx i U
  have initial := Initial.Access.actualDue_le rx hx C H E W far full hq hdir valid netpay
  have actual (i : Fin L.m) :=
    (add_le_add (Initial.Access.adjustedDue_le rx hx C H E W far i) le_rfl).trans (initial i)
  have sites (i : Fin L.m) (positive : 0 < Initial.Access.adjustedDue rx hx C H E W far i) :
      pendingSite W i := by
    have h := (lt_add_of_pos_left _ positive).trans_le (actual i)
    have h₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 18.55) (Early.funds_nn L i)).trans_lt h
    have hz : (L.trial i).z < (k0:ℝ) := lt_of_not_ge fun hk =>
      h₀.not_ge (actual_upper_paid H E W hc hT hfar full hp hq hdir hl hw ws hpos hk)
    refine ⟨hz,Cheap.remaining_far H E W hc hT hfar full hp hq hdir hl hw ws hpos hz ?_⟩
    unfold Initial.Access.adjustedDue at positive
    linarith only [positive,initial i]
  have regions := fun Q => Initial.Access.LowWalls.positive_settledRegion hc hx C ht (extraEnabled L (B.en rx))
    (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) Q valid (rate_allowed _ hr)
  refine ⟨exteriorCredit L (tourOpt c),fun _ _ => exteriorCredit_bound L le_rfl,Or.inr ?_⟩
  intro panel mixed
  have ext := Initial.Access.regional_exterior hc hx C ht (extraEnabled L (B.en rx))
    (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) hn unit panel mixed
  have shift : 0 ≤ shiftRoom (m.H s) (m.D s) (m.residual s) :=
    shiftRoom_nonneg (Δ:=1-∑ e ∈ K₀, c e) (by linarith only [tight]) good.le
  have extra := extraRoom_nonneg W hc rx full hT hn unit ht shift low ext
  have spare := Initial.Access.siteSlack_nonneg hc hx C ht (extraEnabled L (B.en rx))
    (Z.extraAt (B.pair rx) B.inc) (rateMap (L:=L) (revisedRate L rx)) valid (rate_allowed _ hr)
  have discount := placement_gap hc hx C ht W rx H E far B hadd hpair hn unit
    (∑ i, Cheap.take L i)
  exact contact_choice W hc rx (.inl rfl)
    (comparison_of_shortage W hc rx full hT hn unit ht H far
      (Initial.Access.adjusted_balance_exact rx hc hx C ht H E W far)
      (fun i => (add_le_add (actual i) le_rfl).trans
        (Initial.Access.covered_sites rx hc hx C H E W hT hfar full hp hq hdir hl hw ws hpos i))
      (fun A => site_alternatives H E W hc hT hfar full hq hdir hw hn unit _ (A.filter (pendingSite W))
        (fun _ hi => (mem_filter.mp hi).2.2.2.2.2.1)
        (fun _ hi => (mem_filter.mp hi).2.2.2.2.2.2) actual)
      sites (fun no => by
        refine hP extra spare discount regions no ?_
        let mass := Z.extraAt (B.pair rx) B.inc
        let rates := rateMap (L:=L) (revisedRate L rx)
        let net := (∑ i, Discount.rest rx W (revisedPrice rx H E far B) i) +
          Initial.Access.gross_revisedRemainder hc hx C ht Z B.inc (B.en rx) (B.pair rx) rx -
          atSites L (siteMargin L (countedSiteCost L rx p q t l)) - (∑ i, Cheap.take L i)
        let directCost := physicalTotal hc hx C ht W rx H E (B.far far) (B.en rx) uniform -
          (∑ i, Cheap.take L i)
        have compare := wall_cost_le hc hx C ht (by omega) H (B.far far) (B.en rx)
          mass rates valid (rate_allowed _ hr) (net - min net directCost)
        exact UnfundedSites.screen W hc rx full H far
          (no _ (wallSaving_valid hc hx C ht (by omega) H (B.far far) (B.en rx)
            (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (extraEnabled L (B.en rx)) mass rates))) compare))

theorem improved_integrality_ratio (law : Exterior.PanelChart.Endpoints)
    (mixed : Exterior.MixedChart.Endpoints) (path : PathEstimates) (projection : SignedConstruction)
    (contacts : ImprovedConstruction) :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  joint_heads_integrality_ratio law mixed ⟨path,projection,joint_of_improved contacts⟩
end Reservations.Manuscript
#print axioms Reservations.Manuscript.joint_of_improved
#print axioms Reservations.Manuscript.improved_integrality_ratio

