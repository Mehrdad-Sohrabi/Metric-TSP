import Reservations.SiteHighSelected
import Reservations.SiteLowJoint

/-! # The high-site rates evaluated on the actual rational LP point -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Bands.Region.Schedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highSingle (i : Fin L.m) := (fH:ℝ) ≤ (L.trial i).z ∧ (y:ℝ) < largeEx L i

theorem rate_ceiling (i : Fin L.m) : (L.trial i).z ≤ 1 := by
  obtain ⟨hx,hb,_⟩ := L.valid i
  unfold Incidence.Trial.z
  linarith only [hx,hb]

theorem high_pair (i : Fin L.m) (h : highSingle L i) :
    HighPair x (L.step i) (smallerEnd L i) (largerEnd L i) := by
  refine ⟨?_,?_,h.1,rate_ceiling L i,h.2,?_⟩
  · rw [smallerEnd,largerEnd]
    split
    · rfl
    exact pair_comm _ _
  · rw [smallerEnd,largerEnd]
    split
    · exact (L.selected i).adj.ne
    exact (L.selected i).adj.ne.symm
  rw [(smallerEnd_spec L i).2]
  have hs : (L.trial i).eligible Incidence.paperPolicy := (L.selected i).eligible
  rcases hs.1 with h|h
  · exact (min_le_left _ _).trans h
  exact (min_le_right _ _).trans h

theorem high_alpha_cast {z : ℚ} (hu : z ≤ 1) :
    (Sites.α z:ℝ) = Incidence.alpha thresholdQ z := by
  have he : (Sites.q:ℝ) = Incidence.odds thresholdQ := by
    change ((Column.theta/(1-Column.theta):ℚ):ℝ) = (Column.theta:ℝ)/(1-(Column.theta:ℝ))
    push_cast
    rfl
  have hj : (Sites.zc:ℝ) = 1-thresholdQ := by
    change ((1-Column.theta:ℚ):ℝ) = 1-(Column.theta:ℝ)
    push_cast
    rfl
  have hu' : (z:ℝ) ≤ 1 := by exact_mod_cast hu
  rw [Sites.α]
  split
  next hz =>
    have hz' : (z:ℝ) < 1-thresholdQ := (Rat.cast_lt.mpr hz).trans_eq hj
    have h1 : (z:ℝ) < 1 := by linarith only [hz',Incidence.paperPolicy.theta_nn]
    push_cast
    rw [he,Incidence.alpha,ite_eq_right h1.ne,min_eq_right]
    rw [div_le_iff₀ (sub_pos.mpr h1),Incidence.odds,div_mul_eq_mul_div,
      div_le_iff₀ (sub_pos.mpr Incidence.paperPolicy.theta_lt)]
    linarith only [hz']
  next hz =>
    have hz' : 1-thresholdQ ≤ (z:ℝ) := hj.symm.trans_le (Rat.cast_le.mpr (not_lt.mp hz))
    rw [Incidence.alpha_above Incidence.paperPolicy.theta_lt hz' hu',Rat.cast_one]

theorem high_constant : (Sites.c:ℝ) =
    (cQ:ℝ)*Incidence.alpha thresholdQ Incidence.paperPolicy.κ₀ := by
  rw [Sites.c,Rat.cast_mul,high_alpha_cast (by decide +kernel : Sites.κ ≤ 1)]
  rfl

def highSecond (i : Fin L.m) := (L.localPlan (L.site i)).branchTwo (L.step i)
def highM (i : Fin L.m) : ℚ :=
  1+exactRate L rx i + if highSecond L i then Sites.θ else 0
def highA (i : Fin L.m) := (cQ:ℝ)*Incidence.alpha thresholdQ (L.trial i).z
def highSmallInc (i : Fin L.m) :=
  (L.localPlan (L.site i)).smallTotal (L.step i) (largerEnd L i)
def highLargeInc (i : Fin L.m) :=
  (L.localPlan (L.site i)).largeTotal (L.step i) (largerEnd L i)

theorem highM_cast (i : Fin L.m) :
    (highM L rx i:ℝ) = (L.localPlan (L.site i)).highCapacity (L.step i) := by
  rw [highM,Rat.cast_add,Rat.cast_add,Rat.cast_one,exactRate_cast,highCapacity]
  rw [apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero]
  rfl

theorem high_amounts_at (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) :
    highSmallInc L i + highLargeInc L i = siteIncrement L i ∧
    (cQ:ℝ)*highSmallInc L i ≤ (Sites.c:ℝ)*((highM L rx i:ℝ)+smallEx L i) ∧
    (cQ:ℝ)*highLargeInc L i ≤ highA L i*((highM L rx i:ℝ)+largeEx L i) := by
  have hQ : (0:ℝ) ≤ cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  obtain ⟨hs,hl⟩ := (L.localPlan (L.site i)).high_amounts hx full (L.in_plan i) (high_pair L i h)
  rw [(smallerEnd_spec L i).2] at hs
  rw [(largerEnd_spec L i).2] at hl
  rw [high_constant,highM_cast,highA,mul_assoc,mul_assoc]
  exact ⟨(L.localPlan (L.site i)).high_split_total _ _,
    mul_le_mul_of_nonneg_left hs hQ,mul_le_mul_of_nonneg_left hl hQ⟩

end Reservations.Assembly
