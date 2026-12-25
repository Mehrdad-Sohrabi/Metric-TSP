import Reservations.SiteHighCounts

/-! # Substituting the physical high-site assignment in (pair:highmargin)
The count comparison removes the small member's rise and the entire
small-member budget cM. The large member retains a separate unused
allocation, including the rate difference on the small excess.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Bands.Region.Schedule
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highZeroExtra (i : Fin L.m) : ℝ :=
  Sites.High.zeroExtra (highLower L rx i) (highSecond L i) (exactRate L rx i)
def highMiddle (i : Fin L.m) : ℝ :=
  Sites.High.middle (highLower L rx i) (highSecond L i) (exactRate L rx i)
def highAssignedExtra (i : Fin L.m) : ℝ :=
  Sites.High.assignedExtra (highLower L rx i) (highSecond L i) (exactRate L rx i)

/-- The net small-member row, indexed by the actual assignment count.
Its positive terms still require the additional fixed and head credits. -/
def highSmallRow (i : Fin L.m) (p : ℝ) :=
  if highCount L i = 0 then highZeroExtra L rx i - (Sites.T:ℝ)*smallEx L i
  else (Sites.r:ℝ)*p + (Sites.Astar:ℝ) + highAssignedExtra L rx i +
    if highCount L i ≤ 2 then
      highMiddle L rx i - (Sites.T:ℝ)*smallEx L i - (gamma:ℝ)*((Sites.U:ℝ)-p)/2 -
        (if highCount L i = 1 then (Sites.c:ℝ)*Sites.U else 0)
    else 0

theorem high_small_row (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    {p : ℝ} (hp : HighOfferAt L i p) :
    highActual L rx i + (cQ:ℝ)*highSmallInc L i ≤ highSmallRow L rx i p +
      (Sites.c:ℝ)*highM L rx i + (Sites.T:ℝ)*smallEx L i := by
  obtain ⟨hn,hmin,hcap,hcost⟩ := high_count_facts L rx i h full hp
  have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
  rw [highActual,Sites.High.actual,highSmallRow]
  by_cases hz : highCount L i = 0
  · have hs : highSmallInc L i = 0 := by
      rw [highSmallInc,(L.localPlan (L.site i)).small_sum hx,
        Finset.card_eq_zero.mp hz,sum_empty]
    rw [ite_eq_left hz,ite_eq_left hz,Sites.High.zero,hm,highZeroExtra,Rat.cast_add,Rat.cast_mul,hs]
    exact le_of_eq (by ring)
  rw [ite_eq_right hz,ite_eq_right hz]
  by_cases h2 : highCount L i ≤ 2
  · have hb := small_one_two (Nat.one_le_iff_ne_zero.mpr hz) h2 hn hmin hcost
    rw [ite_eq_left h2,ite_eq_left h2,Sites.High.oneTwo,hm,highMiddle,highAssignedExtra]
    simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,show ((2:ℚ):ℝ) = 2 by norm_num]
    linarith only [hb]
  have hb := small_three (show 3 ≤ highCount L i by omega) hn (high_small_bound L i) hmin hcap hcost
  rw [ite_eq_right h2,ite_eq_right h2,Sites.High.three,hm,highAssignedExtra]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,show ((3:ℚ):ℝ) = 3 by norm_num,
    show Sites.y = y from rfl,show Sites.cQ = cQ from rfl]
  linarith only [hb]

def highUnused (i : Fin L.m) :=
  highA L i*((highM L rx i:ℝ)+L.excess i) - (Sites.c:ℝ)*smallEx L i -
    (cQ:ℝ)*highLargeInc L i

theorem highA_min (i : Fin L.m) (h : highSingle L i) :
    (Sites.c:ℝ) ≤ highA L i := by
  have hQ : (0:ℝ) ≤ cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hz : Incidence.paperPolicy.κ₀ ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans h.1
  have hu := rate_ceiling L i
  have hk0 := Incidence.paperPolicy.nonneg.trans Incidence.paperPolicy.ordered
  have hl := Incidence.paperPolicy.theta_lt
  have hn := Incidence.paperPolicy.theta_nn
  rw [highA,high_constant]
  apply mul_le_mul_of_nonneg_left _ hQ
  rcases hu.eq_or_lt with he|he
  · rw [he,Incidence.alpha_above hl (sub_le_self _ hn) le_rfl]
    exact (Incidence.alpha_interval hn hl hk0 (hz.trans hu)).2
  have hk := hz.trans_lt he
  rw [Incidence.alpha,Incidence.alpha,ite_eq_right hk.ne,ite_eq_right he.ne]
  refine min_le_min le_rfl ((div_le_div_iff₀ (sub_pos.mpr hk) (sub_pos.mpr he)).mpr ?_)
  have hh := mul_le_mul_of_nonneg_left hz (Incidence.odds_nonneg hn hl)
  linarith only [hh]

theorem highUnused_nn (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) : 0 ≤ highUnused L rx i := by
  have ha := (high_amounts_at L rx i h full).2.2
  have hh := mul_le_mul_of_nonneg_right (highA_min L i h) (high_small_nn L i)
  rw [highUnused,← small_add_large]
  linarith only [ha,hh]

/-- Remaining high-site price after paying both increments. The term Δ
is the additional saving near f_H and in the spoke comparison. -/
def highRow (i : Fin L.m) (p : ℝ) :=
  highCommon L rx i - siteY L L.sideCredit i + highSmallRow L rx i p +
    highImprovement L rx i - highUnused L rx i - highExteriorExtra L i - 0.000000200

theorem high_row (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) {p : ℝ} (hp : HighOfferAt L i p) :
    siteCharge L L.sideCredit i + memberBill L i < highRow L rx i p := by
  have hcheck := high_target_at L rx i h
  have hsmall := high_small_row L rx i h full hp
  have hb := high_exterior L i
  have hinc := (high_amounts_at L rx i h full).1
  rw [siteCharge,← hinc,highRow,highUnused]
  linarith only [hcheck,hsmall,hb]

end Reservations.Assembly
