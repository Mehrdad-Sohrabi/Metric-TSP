import Reservations.SiteCountSecond
import Reservations.SiteCountCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Keeping the exact count spares in the input of the joint comparison

The first lower row keeps the difference between its earned large
credit and its requested amount. The second lower row with a small
assignment can use the zero-count entry of the same comparison.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2900000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def secondSurplus (i : Fin L.m) : ℝ :=
  if highSingle L i ∧ (L.trial i).z ≤ 0.260 ∧ highSecond L i = true ∧ highCount L i ≠ 0
  then 0.170 else 0

def countedSiteCost (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) :=
  discountedSiteCost L rx p q t l i - assignedSurplus L rx i - secondSurplus L i

theorem assignedSurplus_nn (i : Fin L.m) : 0 ≤ assignedSurplus L rx i := by
  rw [assignedSurplus]
  split
  next h => exact sub_nonneg.mpr (assigned_large L rx i h.1)
  exact le_rfl

theorem secondSurplus_nn (i : Fin L.m) : 0 ≤ secondSurplus L i := by
  rw [secondSurplus]
  split <;> norm_num

theorem counted_small (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) {p : ℝ} (hp : HighOfferAt L i p) :
    highActual L rx i + (cQ:ℝ)*highSmallInc L i + assignedSurplus L rx i ≤
      lowerSmallRow L rx i p + largeClaim L rx i +
        (Sites.c:ℝ)*highM L rx i + (Sites.T:ℝ)*smallEx L i := by
  rw [assignedSurplus]
  split
  next hv =>
    have hb := first_small L rx i h (large_first L rx i hv.1) full hp
    rw [firstSmall,ite_eq_right hv.2] at hb
    rw [lowerSmallRow,ite_eq_left hv.1,ite_eq_right hv.2]
    linarith only [hb]
  rw [add_zero]
  exact lower_small L rx i h full hp

private theorem zero_target_at (i : Fin L.m) (h : highSingle L i) :
    0.000000200 < allowance L i - (cQ:ℝ)*chi*(L.excess i+min (L.excess i) 2) -
      highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*highM L rx i +
      highCommon L rx i + (Sites.High.actual 0 (highLower L rx i) (highSecond L i) (exactRate L rx i):ℝ) + highImprovement L rx i := by
  have hz : Sites.fH ≤ exactRate L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast]
    exact h.1
  have hu : exactRate L rx i ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [exactRate_cast,Rat.cast_one]
    exact rate_ceiling L i
  have hE : 0 ≤ exactSmall L rx i + exactLarge L rx i := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero,exactTotal_cast]
    rw [← small_add_large]
    exact add_nonneg (high_small_nn L i) (high_large_nn L i)
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans h.1
  have ht := (Rat.cast_lt (K := ℝ)).mpr
    (Sites.High.high_target 0 (highSecond L i) _ _ hz hu hE)
  have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
  rw [hm,show ((0.000000200:ℚ):ℝ) = 0.000000200 by norm_num] at ht
  rw [allowance_eq_scAllow,sc_lowAllowance L i hk,add_zero]
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,site_balance_cast,high_alpha_cast hu,
    Rat.cast_min] at ht
  have het := exactTotal_cast L rx i
  rw [Rat.cast_add] at het
  rw [het,exactRate_cast,show ((2:ℚ):ℝ) = 2 by norm_num] at ht
  exact ht

theorem counted_target_at (i : Fin L.m) (h : highSingle L i) :
    0.000000200 + secondSurplus L i ≤ allowance L i -
      (cQ:ℝ)*chi*(L.excess i+min (L.excess i) 2) -
      highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*highM L rx i +
      highCommon L rx i + highActual L rx i + highImprovement L rx i := by
  rw [secondSurplus]
  split
  next hh =>
    have ht := zero_target_at L rx i h
    have hz : exactRate L rx i ≤ 0.260 := by
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [exactRate_cast,show ((0.260:ℚ):ℝ) = 0.260 by norm_num]
      exact hh.2.1
    have hd := Grid.sc_le (Sites.High.near_second_count hz hh.2.2.2)
    have he : Sites.High.actual 0 true true (exactRate L rx i) =
        Sites.High.zero true true (exactRate L rx i) := by rw [Sites.High.actual,ite_eq_left rfl]
    rw [Rat.cast_add,show ((0.170:ℚ):ℝ) = 0.170 by norm_num] at hd
    rw [count_lower L rx hh.2.1,hh.2.2.1,he] at ht
    rw [highActual,count_lower L rx hh.2.1,hh.2.2.1]
    linarith only [ht,hd]
  rw [add_zero]
  exact (high_target_at L rx i h).le

theorem counted_price (full : ∀ R, (L.localPlan R).Full)
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l : Fin L.m → ℝ}
    (ht : HighDirections L t)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      discountedSiteCost L rx p q t l i) (i : Fin L.m) :
    siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      countedSiteCost L rx p q t l i := by
  rw [countedSiteCost]
  by_cases hi : highSingle L i
  · have hcheck := counted_target_at L rx i hi
    have hsmall := counted_small L rx i hi (full _) ((ht i).1 hi)
    have hb := full_high_exterior L i
    have hinc := (high_amounts_at L rx i hi (full _)).1
    rw [discountedSiteCost,siteReturn,ite_eq_left hi,lowerNetSiteCost,ite_eq_left hi,
      siteCharge,← hinc,lowerHighRow,highReserve,highSurplus,highUnused]
    linarith only [hcheck,hsmall,hb]
  have hu : ¬usesLarge L rx i := fun h => hi h.1
  simp only [assignedSurplus,secondSurplus,hu,hi,false_and,ite_false,sub_zero]
  exact net i

theorem counted_all (full : ∀ R, (L.localPlan R).Full)
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l l' : Fin L.m → ℝ}
    (ht : HighDirections L t)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      discountedSiteCost L rx p q t l' i) (i : Fin L.m) :
    siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      countedSiteCost L rx p q t l i := by
  refine counted_price L rx full ht (fun j => (net j).trans_eq ?_) i
  unfold discountedSiteCost lowerNetSiteCost lowerHighRow highReserve
  split <;> ring

end Reservations.Assembly
