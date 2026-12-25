import Reservations.CloudSecondaryCredit
import Reservations.CloudKruskalFeeLow
import Reservations.CloudKruskalFeeSpoke
import Reservations.CloudKruskalFeeCount
import Reservations.CloudKruskalFeeMargin
import Reservations.CloudKruskalFeeRevised
import Reservations.CloudCycleHigh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Every additional component pays the same fee.

The low-price cases keep the tariff margins. The upper-price cases
recover actual unused local charges. At active second-branch sites
the remaining fee is paid by the spoke comparison. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Grid Bands.Schedules
open Discount.Cutoff Discount Column Bands.Region.Schedule
set_option maxHeartbeats 3400000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}

local notation "𝕔" => countedSiteCost L rx p q t l

theorem fee_secondary {C : ChildTrees d} (E : H.plan.Placed C) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i -
      Paths.Global.improvement L i ≤ (𝕔) i)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i +
      L.price i * siteMargin L (𝕔) i ≤ netBill rx H far W i)
    (physical : ∀ i, pay i + 18.55 * Early.funds L i ≤
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
      L.price i * siteReserve L i - 14.55 * shareAt W i)
    (ha : FarDirections L far) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (secondary : SecondaryPaid L rx w) (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) + secondaryCredit W i ≤
      max 0 (-pay i) + spokeFee L rx i := by
  by_cases primary : L.Principal i
  · rw [secondaryCredit,ite_eq_left primary,add_zero]
    change (L.step i).increase (L.site i) = 0 at primary
    rw [primary,Nat.cast_zero,mul_zero]
    exact add_nonneg (le_max_left ..) (spokeFee_nonneg L rx i)
  rw [secondaryCredit,ite_eq_right primary,add_comm _ (14.55 * shareAt W i)]
  by_cases active : i ∈ activeSpokes L rx ∧ bothTouched L i
  · rw [spokeFee,ite_eq_left active,active.2.2.1,Nat.cast_one,mul_one]
    refine add_le_add (le_trans ?_ (le_max_right _ _)) le_rfl
    have hi : highSingle L i := (mem_filter.mp active.1).2.1
    have hk := Incidence.paperPolicy.ordered'.trans hi.1
    change (k0:ℝ) ≤ (L.trial i).z at hk
    have off : ¬lowPairUsed L i := fun t => hk.not_gt t.1
    have hn : ¬countFirst L i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans active.2.1)
    have h := covered i
    rw [netBill,finalBill,ite_eq_right off,caseBill,ite_eq_right hk.not_gt,
      ite_eq_left active.1,upperDue,ite_eq_left hi] at h
    have pos := sitePrice_nonneg L i
    have hs := mul_nonneg pos (show 0 ≤ siteMargin L (𝕔) i from sub_nonneg.mpr (net i))
    rw [ite_eq_left (show ¬countFirst L i ∧ (L.step i).increase (L.site i) ≠ 0 from ⟨hn,primary⟩)] at h
    rw [componentFees,active.2.2.1,Nat.cast_one] at h
    split at h <;> linarith only [h,pos,hs,Early.funds_nn L i,side_receipt_nn L i]
  apply le_trans _ (le_add_of_nonneg_right (spokeFee_nonneg L rx i))
  apply le_trans _ (le_max_right ..)
  suffices hh : pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 by
    linarith only [hh]
  rcases lt_or_ge (L.trial i).z (k0:ℝ) with low|hk
  · exact fee_low hc hT full net covered hq primary low
  have under (a : actualPrice rx H E far i + 0.062563*((L.step i).increase (L.site i):ℝ) ≤
      activeAmount L rx i) :
      pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
    have q₁ := fee_revised_upper H E W hc hT hq ht hw hk a
    linarith only [q₁,physical i,Early.funds_nn L i]
  have underFee (a : actualPrice rx H E far i + componentFees L i ≤ activeAmount L rx i) :
      pay i + 14.55 * shareAt W i + 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤ 0 := by
    apply under
    rw [componentFees] at a
    linarith only [a,Nat.cast_nonneg (α:=ℝ) ((L.step i).increase (L.site i))]
  rcases lt_or_ge (L.trial i).z (fH:ℝ) with hm|hz
  · have off : i ∉ activeSpokes L rx := fun h => hm.not_ge (mem_filter.mp h).2.1.1
    apply underFee
    rw [activeAmount,ite_eq_right off]
    exact medium_fee_price H E ha full hp hq ht hw hk hm
  rcases le_or_gt (largeEx L i) (y:ℝ) with hy|hy
  · exact fee_two_small hc hT full covered primary hz hy
  have hi : highSingle L i := ⟨hz,hy⟩
  by_cases direct : mateDifference x (L.step i) ≤ (L.trial i).z ∨ 2 ≤ (L.step i).increase (L.site i)
  · exact fee_high_direct hc hT net covered hi direct
  have hd := lt_of_not_ge (not_or.mp direct).1
  have h₁ : (L.step i).increase (L.site i) = 1 := by
    change (L.step i).increase (L.site i) ≠ 0 at primary
    have := (not_or.mp direct).2
    omega
  by_cases good : charged L rx i ∨ smallerEnd L i = (L.step i).U ∨ highCount L i = 0
  · exact underFee (high_fee_price H E ha full hp hq ht hl hw secondary positive hi hd h₁ good)
  have hV : smallerEnd L i = (L.step i).V := by
    have ne : smallerEnd L i ≠ (L.step i).U := fun h => good (.inr (.inl h))
    rw [smallerEnd] at ne ⊢
    split
    next h => exact (ne (ite_eq_left h)).elim
    rfl
  have nonzero : highCount L i ≠ 0 := fun h => good (.inr (.inr h))
  have nonone : highCount L i ≠ 1 := fun h => good (.inl (.inl h))
  have hs : highSecond L i = true := by
    apply Bool.eq_true_of_not_eq_false
    intro first
    have := fee_first_count (full _) hi hd first hV
    omega
  have many : 3 ≤ highCount L i := by
    have non2 : highCount L i ≠ 2 := fun h => good (.inl (.inr ⟨h,
      fun lower => Bool.false_ne_true (lower.2.symm.trans hs)⟩))
    omega
  rcases le_or_gt (L.trial i).z (0.5:ℝ) with small|large
  · have none : ¬countFirst L i := fun h => Bool.false_ne_true (h.2.2.1.symm.trans hs)
    have margin : 0.063 ≤ siteMargin L (𝕔) i :=
      le_sub_iff_add_le.mpr (fee_three_margin L rx full ht i hi hs many small)
    apply fee_upper_margin hc hT covered hk
    rw [upperDue,ite_eq_left hi,ite_eq_right direct,ite_eq_left ⟨none,primary⟩,h₁,Nat.cast_one]
    linarith only [margin]
  exact under (second_fee_price H E ha full hp hq ht hl hw secondary positive hi hd h₁ hs
    many large.le active)

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.fee_secondary
