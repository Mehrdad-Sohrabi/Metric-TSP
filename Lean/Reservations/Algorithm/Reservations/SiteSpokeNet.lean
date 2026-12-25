import Reservations.SiteRootNet
import Reservations.JointOmission
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Payment by the seven-term spoke bound at the actual upper-rate sites

The large member's restoration remains explicit. From the second
nonprincipal component onward the small restoration is already paid.
For a single component and in the absence of a component we retain
only the uncharged part of the small restoration.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 3300000
set_option maxRecDepth 7700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def largeRefund (i : Fin L.m) :=
  (gamma:ℝ)*HeadT1.refund x (Fin.last n) (largerEnd L i)
def smallRefund (i : Fin L.m) :=
  (gamma:ℝ)*HeadT1.refund x (Fin.last n) (smallerEnd L i)

def unpaidTail (i : Fin L.m) :=
  largeRefund L i + if 2 ≤ (L.step i).increase (L.site i) ∨ charged L rx i then 0 else smallRefund L i

theorem restoration_split (i : Fin L.m) :
    rootRestoration L i = smallRefund L i + largeRefund L i := by
  rw [rootRestoration,smallRefund,largeRefund,← mul_add]
  unfold smallerEnd largerEnd
  split
  · rfl
  rw [add_comm]
  rfl

theorem small_refund_cap (i : Fin L.m) :
    smallRefund L i ≤ (gamma:ℝ)*smallEx L i/2 ∧ smallRefund L i ≤ (gamma:ℝ)*y/2 := by
  have h : smallRefund L i ≤ (gamma:ℝ)*smallEx L i/2 := by
    rw [smallRefund,HeadT1.refund,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
    split
    · rw [mul_zero]
      exact div_nonneg (mul_nonneg gamma_nn (high_small_nn L i)) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (HeadT1.restore_half (high_small_nn L i)) gamma_nn]
  exact ⟨h,by linarith only [h,mul_le_mul_of_nonneg_left (high_small_bound L i) gamma_nn]⟩

theorem tail_remaining (i : Fin L.m) :
    rootRestoration L i - highRestoration L rx i ≤ unpaidTail L rx i +
      if 2 ≤ (L.step i).increase (L.site i) then (gamma:ℝ)*y/2 else 0 := by
  have hh : smallRefund L i ≤ (gamma:ℝ)*HeadT1.restore (smallEx L i) := by
    rw [smallRefund,HeadT1.refund,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
    exact mul_le_mul_of_nonneg_left (by split; exacts [HeadT1.restore_nn _,le_rfl]) gamma_nn
  have h0 := mul_nonneg gamma_nn (HeadT1.restore_nn (smallEx L i))
  rw [restoration_split,highRestoration,unpaidTail]
  by_cases hn : 2 ≤ (L.step i).increase (L.site i)
  · rw [ite_eq_left (.inl hn : 2 ≤ (L.step i).increase (L.site i) ∨ charged L rx i),ite_eq_left hn]
    split <;> linarith only [h0,(small_refund_cap L i).2]
  simp only [hn,false_or,ite_false]
  split <;> linarith only [hh]

theorem upper_net_spoke {l w : Fin L.m → ℝ}
    (full : ∀ R, (L.localPlan R).Full) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ) (t : Fin L.m → ℝ)
    (i : Fin L.m) (hi : highSingle L i) (hz : 0.61 ≤ (L.trial i).z)
    (hd : 2 ≤ (L.step i).increase (L.site i) ∨ directSpoke L rx i) :
    rootNetRemainder L rx p q t l w i ≤
      highGain L rx i (t i) + unpaidTail L rx i +
      (highImprovement L rx i - highUnused L rx i + spokeCharge L rx i) -
        componentFees L i - highExteriorExtra L i - 0.000000200 := by
  have hm := ordinary_spoke_gap L rx hw hp full i hi hz hd
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  rw [rootNetRemainder,ite_eq_right hk.not_gt,ite_eq_right hi.1.not_gt,ite_eq_left hi.2,
    residualHigh,upper_reserve L rx hl i hz]
  linarith only [hm,tail_remaining L rx i]

theorem selected_covered {l w : Fin L.m → ℝ}
    (full : ∀ R, (L.localPlan R).Full) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (hp : SecondaryPaid L rx w)
    (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ) (t : Fin L.m → ℝ)
    (i : Fin L.m) (hi : highSingle L i) (hz : 0.61 ≤ (L.trial i).z)
    (hd : 2 ≤ (L.step i).increase (L.site i) ∨ directSpoke L rx i)
    (pos : 0 < highImprovement L rx i) :
    L.price i * rootNetRemainder L rx p q t l w i ≤
      L.price i * (highGain L rx i (t i) + unpaidTail L rx i -
        componentFees L i - highExteriorExtra L i - 0.000000200) +
        Spokes.s7 L (L.price i) (highLargeInc L) i := by
  have hm := upper_net_spoke L rx full hl hw hp p q t i hi hz hd
  linarith only [mul_le_mul_of_nonneg_left hm (sitePrice_nonneg L i),
    Discount.selected L rx i hi (full _) hz pos]

theorem spoke_nonpositive (i : Fin L.m) (hi : highSingle L i)
    (full : ∀ R, (L.localPlan R).Full) (hn : highImprovement L rx i ≤ 0) :
    highImprovement L rx i - highUnused L rx i + spokeCharge L rx i ≤ 0 := by
  have hu := highUnused_nn L rx i hi (full _)
  rw [spokeCharge]
  split
  next h2 =>
    have hq : (2:ℝ) ≤ (L.step i).increase (L.site i) := by exact_mod_cast h2
    have hc : (0:ℝ) ≤ Sites.omittedCost := by
      exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.omittedCost)
    have hr : 0 ≤ (Column.R:ℝ)-0.073 := by norm_num [Column.R,Column.B,Column.f,Column.zeta,
      Column.mu,Column.rho,Column.v]
    linarith only [hn,hu,hc,mul_nonneg (sub_nonneg.mpr hq) hr]
  split
  · linarith only [hn,min_le_left (highUnused L rx i) (largeLimit L i)]
  linarith only [hn,hu]

end Reservations.Assembly
