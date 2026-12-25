import Reservations.CloudAcyclicRemoved
import Reservations.CloudAcyclicSpoke
import Reservations.SiteHighSettlement
import Reservations.SiteSideMiss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Prices for the silent mate of a high-rate pair. -/
noncomputable section
namespace Reservations.Assembly.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar Column
open Bands.Region.Schedule Discount Incidence
set_option maxHeartbeats 2000000
set_option maxRecDepth 7800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {C : ChildTrees D} {i : Fin L.m} {g : ℝ}

def allowance (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  highUnused L rx i - highImprovement L rx i +
    (if i ∈ activeSpokes L rx then
       highImprovement L rx i - highUnused L rx i + spokeCharge L rx i else 0) +
    (if i ∈ activeSpokes L rx ∧ (L.step i).increase (L.site i) = 0
       then 0.8 * highUnused L rx i else 0)

def penalty (L : D.Schedules hx) (i : Fin L.m) :=
  if 2 ≤ (L.step i).increase (L.site i) then
    0.275 + (((L.step i).increase (L.site i):ℝ)-2)*((Column.R:ℝ)-0.073) else 0

def need (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  residualContact L rx i + highCommon L rx i

def funds (L : D.Schedules hx) (i : Fin L.m) :=
  siteY L L.sideCredit i + Paths.Global.improvement L i - componentFees L i

def silent (L : D.Schedules hx) (i : Fin L.m) :=
  smallerEnd L i = (L.step i).V → highCount L i = 0

def large (L : D.Schedules hx) (i : Fin L.m) :=
  largerEnd L i = (L.step i).V

def eligible (L : D.Schedules hx) (C : ChildTrees D) (i : Fin L.m) (g : ℝ) : Prop :=
  0 ≤ g ∧ g ≤ (cutSum x (L.V i) - 2)/2 ∧ g ≤ mateDifference x (L.step i) - (L.trial i).z ∧
    g ≤ removedVolume L C i

theorem rates :
    0.48 ≤ (gamma:ℝ) ∧ (gamma:ℝ) ≤ 0.49 ∧ 1.883 ≤ (Column.d:ℝ) ∧
      1.16 ≤ (Column.R:ℝ) ∧ 0.365 ≤ (Column.theta:ℝ) ∧
      0.245 ≤ (fH:ℝ) ∧ 0.31 ≤ (Sites.c:ℝ) ∧ (gamma:ℝ)/2 ≤ (Sites.T:ℝ) := by
  have h : ((48/100:ℚ):ℝ) ≤ gamma ∧ (gamma:ℝ) ≤ ((49/100:ℚ):ℝ) ∧
      ((1883/1000:ℚ):ℝ) ≤ Column.d ∧ ((116/100:ℚ):ℝ) ≤ Column.R ∧
      ((365/1000:ℚ):ℝ) ≤ Column.theta ∧ ((245/1000:ℚ):ℝ) ≤ fH ∧
      ((31/100:ℚ):ℝ) ≤ Sites.c ∧ ((gamma/2:ℚ):ℝ) ≤ Sites.T := by
    exact ⟨sc_le (by decide +kernel),sc_le (by decide +kernel),sc_le (by decide +kernel),
      sc_le (by decide +kernel),sc_le (by decide +kernel),sc_le (by decide +kernel),
      sc_le (by decide +kernel),sc_le (by decide +kernel)⟩
  norm_num at h ⊢
  exact h

theorem small_mate (hn : ¬ large L i) : smallerEnd L i = (L.step i).V := by
  unfold large largerEnd at hn
  unfold smallerEnd
  split
  next h => exact False.elim (hn (ite_eq_left h))
  rfl

theorem small_cost (he : eligible L C i g) (hn : ¬ large L i) :
    (gamma:ℝ)*g ≤ (Sites.T:ℝ)*smallEx L i := by
  have hh := (smallerEnd_spec L i).2
  rw [small_mate hn] at hh
  have hv : cutSum x (L.V i) - 2 = smallEx L i := hh
  have hb := he.2.1
  rw [hv] at hb
  linarith only [mul_le_mul_of_nonneg_left hb (le_trans (by norm_num) rates.1),
    mul_le_mul_of_nonneg_right rates.2.2.2.2.2.2.2 (high_small_nn L i)]

theorem excess_cost (he : eligible L C i g) : 2*g ≤ L.excess i := by
  have b : g ≤ (cutSum x (L.V i) - 2)/2 := he.2.1
  change g ≤ (L.trial i).right/2 at b
  linarith only [b,(sc_cut L i).1,sc_left_right L i]

theorem first_charge (rx : RationalData x) (hi : highSingle L i)
    (hf : highSecond L i = false) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    need L rx i ≤ 0.640 := by
  have no : ¬usesLarge L rx i := fun h => hd.not_ge h.2.2.2.2.2
  obtain ⟨hz,ha,_⟩ := first_secondary_claim L rx i hi hf
  simp only [need,residualContact,largeClaim,ite_eq_right no]
  split <;> linarith only [hz,ha,small_price_nn L i,upperExtra_bound L rx i]

theorem first_paid_small (rx : RationalData x) (hi : highSingle L i)
    (hf : highSecond L i = false) (hd : (L.trial i).z < mateDifference x (L.step i))
    (hm : silent L i) (he : eligible L C i g) (hn : ¬ large L i) :
    need L rx i + (gamma:ℝ)*g ≤ 0.640 := by
  have no : ¬usesLarge L rx i := fun h => hd.not_ge h.2.2.2.2.2
  rw [need,residualContact,ite_eq_left (hm (small_mate hn)),largeClaim,ite_eq_right no]
  linarith only [(first_secondary_claim L rx i hi hf).1,small_cost he hn]

theorem second_contact (rx : RationalData x) (hs : highSecond L i = true)
    (hl : highLower L rx i = false) (hz : 0.6 ≤ (L.trial i).z) :
    need L rx i ≤ (Sites.Bplus:ℝ)-0.073+0.614 := by
  have hn : ¬ usesLarge L rx i := fun h => Bool.false_ne_true (hl.symm.trans h.2.1)
  rw [need,high_common_eq,ite_eq_left hs,highAdditional,ite_eq_left hs,hl,ite_eq_right Bool.false_ne_true,
    residualContact]
  have hj : highJ3 L i ≤ 0.48*(1-(L.trial i).z) := min_le_left ..
  split
  · rw [highZeroExtra,Sites.High.zeroExtra,hs,hl,largeClaim,ite_eq_right hn]
    simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
      show ((2:ℚ):ℝ) = 2 by norm_num,exactRate_cast]
    have he := sc_le (by decide +kernel : Sites.L ≤ 526/1000)
    push_cast at he
    linarith only [hj,small_price_nn L i,hz,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (rate_ceiling L i))]
  rw [highAssignedExtra,Sites.High.assignedExtra,hs,hl,upperExtra,ite_eq_left hs]
  have he := sc_le (by decide +kernel : (Sites.γ+Sites.σ)*Sites.θ ≤ 2/10)
  simp only [ite_true,Bool.false_eq_true,ite_false]
  push_cast at he ⊢
  linarith only [he,hj,hz]

end Reservations.Assembly.Mate
