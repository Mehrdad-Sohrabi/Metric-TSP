import Reservations.SiteLowExterior
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # An assigned selected member at a low site, including the actual bonus shortfall -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 2450000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

/-- Cost of clearing a root-containing member beyond its half-excess allowance. -/
def rootHalfExcess (x : Vec (n+1)) (U : Piece (n+1)) :=
  if Fin.last n ∈ U then (gamma:ℝ)*3*Grid.excess x U/2 else 0

theorem root_excess_bound {U : Piece (n+1)} (he : 0 ≤ Grid.excess x U) :
    (gamma:ℝ)*HeadT1.rootOrRestore x (Fin.last n) U ≤
      (gamma:ℝ)*Grid.excess x U/2 + rootHalfExcess x U := by
  rw [HeadT1.rootOrRestore,rootHalfExcess]
  split
  · exact le_of_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left (HeadT1.restore_half he) gamma_nn]

theorem low_member_price (Z : SiteRequests L) (i : Fin L.m) (U : Piece (n+1))
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y) :
    (cQ:ℝ)*chi*phiBill (Grid.excess x U) + Z.headAdd i U +
      (gamma:ℝ)/2*Column.phi*j ≤ (Sites.Ss:ℝ)*j + rootHalfExcess x U := by
  have h0' : (0:ℝ) ≤ j := Rat.cast_nonneg.mpr h0
  have hy' : (j:ℝ) ≤ (y:ℝ) := Rat.cast_le.mpr hy
  have hh := endpoint_excess x U hj h0'
  have ha := root_excess_bound (x := x) (U := U) (h0'.trans_eq hh.symm)
  have hb := selected_exterior h0' hy'
  have hs : HeadSite.surcharge (j:ℝ) (Z.incoming i U) ≤ max 0 (HeadSite.halfExtra (j:ℝ)) := by
    rw [HeadSite.surcharge]
    split
    · exact le_rfl
    exact le_max_left ..
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  rw [headAdd,hh]
  rw [hh] at ha
  rw [halfExterior,baseExterior] at hb
  linarith only [ha,hb,mul_le_mul_of_nonneg_left hs hn]

theorem assigned_base_price (i : Fin L.m) (U : Piece (n+1)) (p : ℝ)
    (hh : (L.localPlan (L.site i)).hasLow (L.step i) U = true)
    (hy : cutSum x U-2 ≤ (y:ℝ)) :
    lowBase L rx i U p = (Sites.Pa (exactRate L rx i):ℝ) +
      (gamma:ℝ)*(1-(L.trial i).z-p)/2 := by
  rw [lowBase,baseLow,lowFixed,lowShortfall]
  simp only [hh,hy,true_and,ite_true,Sites.Pa,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_one,contactCharge_cast,show ((3:ℚ):ℝ) = 3 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num]
  rw [exactRate_cast]
  rfl

theorem assigned_head_cost {a j z : ℚ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    {p : ℝ} (hp : p ≤ 1-(z:ℝ)) :
    (Sites.bonus a j (1-z):ℝ) - (gamma:ℝ)*(1-(z:ℝ)-p)/2 ≤
      (gamma:ℝ)/2*Column.phi*j + activeGain a j p := by
  have ha0 : (0:ℝ) ≤ a := Rat.cast_nonneg.mpr ha
  have ha1 : (a:ℝ) ≤ 1 := by exact_mod_cast ha'
  have h := gain_shift (e := (j:ℝ)) ha0 ha1 hp
  simp only [Sites.bonus,Sites.posPart,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_max,Rat.cast_zero,Rat.cast_one,show ((3:ℚ):ℝ) = 3 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.φ = Column.phi from rfl,
    show Sites.γ = gamma from rfl]
  unfold activeGain at h ⊢
  linarith only [h]

def activatedLow (j : ℚ) (p : ℝ) :=
  activeGain (Sites.Low.assignedCoeff j) j p

theorem assigned_member_paid (Z : SiteRequests L) (i : Fin L.m) (U : Piece (n+1))
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hh : (L.localPlan (L.site i)).hasLow (L.step i) U = true)
    {p : ℝ} (hp : p ≤ 1-(L.trial i).z) :
    (Sites.Low.memberCredit true (exactRate L rx i) j:ℝ) - lowBase L rx i U p +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + Z.headAdd i U - (Sites.Ss:ℝ)*j ≤
    activatedLow j p + (Sites.assigned j:ℝ)/2 + rootHalfExcess x U := by
  have he := low_member_price L Z i U hj h0 hy
  have hy' : cutSum x U-2 ≤ (y:ℝ) := hj.trans_le (Rat.cast_le.mpr hy)
  obtain ⟨_,hw⟩ := Sites.Low.witness Sites.f j le_rfl (by decide +kernel) h0 hy
  have hp' : p ≤ 1-(exactRate L rx i:ℝ) := by rw [exactRate_cast]; exact hp
  have ha := assigned_head_cost (j := j) hw.assignedLo hw.assignedHi hp'
  rw [exactRate_cast] at ha
  rw [assigned_base_price L rx i U p hh hy',Sites.Low.memberCredit,ite_eq_left rfl,
    Rat.cast_add,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,activatedLow]
  linarith only [he,ha]

end Reservations.Assembly
