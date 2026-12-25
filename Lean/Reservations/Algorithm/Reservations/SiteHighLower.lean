import Reservations.SiteHighNet

/-!
# First branch below one half (§12)

With two assignments, the capacity inequality pays the second alternative
in F_lo. With one assignment, the extra unused allowance reduces F_lo
to the full bonus at u₀. For the primary sites where both members stop,
the large-member credit also pays A for any positive assignment count.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem small_two_lower {p t I j M : ℝ}
    (hj : j ≤ (y:ℝ))
    (hmin : 2*((Sites.U:ℝ)-p) ≤ t)
    (hcap : 2*(Sites.U:ℝ) - (M+j) ≤ t)
    (hcost : (cQ:ℝ)*I + (cQ:ℝ)*t ≤ (Sites.c:ℝ)*2*Sites.U) :
    (Sites.r:ℝ)*Sites.U - 2*(Sites.c:ℝ)*Sites.U +
      ((Sites.T:ℝ)*y + ((cQ:ℝ)-(Sites.r:ℝ)/2)*(2*Sites.U-M-y)) + (cQ:ℝ)*I ≤
      (Sites.r:ℝ)*p + (Sites.T:ℝ)*j := by
  obtain ⟨hc,_,hr,_,_,hT,_,_⟩ := small_price_facts
  have hb : (Sites.T:ℝ) ≤ (cQ:ℝ) - (Sites.r:ℝ)/2 := by
    exact_mod_cast (by decide +kernel : Sites.T ≤ cQ - Sites.r/2)
  have ht := mul_le_mul_of_nonneg_left hmin hr
  have he := mul_le_mul_of_nonneg_left hcap (hc.trans (hT.trans hb))
  have hx := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hb)
  linarith only [hcost,ht,he,hx]

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def firstLower (i : Fin L.m) := highLower L rx i = true ∧ highSecond L i = false

theorem firstLower_middle (i : Fin L.m) (h : firstLower L rx i) :
    highMiddle L rx i =
    min ((Sites.c:ℝ)*Sites.U + Sites.Gstar)
      ((Sites.T:ℝ)*y + ((cQ:ℝ)-(Sites.r:ℝ)/2)*(2*Sites.U-(highM L rx i:ℝ)-y)) := by
  have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
  rw [highMiddle,Sites.High.middle,hm,ite_eq_right (show highSecond L i ≠ true by simp [h.2]),
      ite_eq_left h.1]
  simp only [Rat.cast_min,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_add,
    show ((2:ℚ):ℝ) = 2 by norm_num]
  rfl

def firstBonus (i : Fin L.m) (p : ℝ) :=
  if highCount L i = 1 then (Sites.Gstar:ℝ) - (Sites.T:ℝ)*smallEx L i -
    (gamma:ℝ)*((Sites.U:ℝ)-p)/2 else 0

def firstSmall (i : Fin L.m) (p : ℝ) :=
  if highCount L i = 0 then highZeroExtra L rx i - (Sites.T:ℝ)*smallEx L i
  else (Sites.r:ℝ)*p + (Sites.Astar:ℝ) + highAssignedExtra L rx i + firstBonus L i p

theorem first_small (i : Fin L.m) (h : highSingle L i) (hy : firstLower L rx i)
    (full : (L.localPlan (L.site i)).Full) {p : ℝ} (hp : HighOfferAt L i p) :
    highActual L rx i + (cQ:ℝ)*highSmallInc L i ≤ firstSmall L rx i p +
      (Sites.c:ℝ)*highM L rx i + (Sites.T:ℝ)*smallEx L i := by
  by_cases h2 : highCount L i = 2
  · obtain ⟨_,hmin,hcap,hcost⟩ := high_count_facts L rx i h full hp
    rw [h2,Nat.cast_ofNat] at hmin hcap hcost
    have hb := small_two_lower (high_small_bound L i) hmin hcap hcost
    have hm : Sites.High.capacity (highSecond L i) (exactRate L rx i) = highM L rx i := rfl
    have hmid := (firstLower_middle L rx i hy).trans_le (min_le_right _ _)
    rw [highActual,Sites.High.actual,firstSmall,firstBonus,h2]
    simp only [show ¬(2:ℕ) = 0 by decide,show ¬(2:ℕ) = 1 by decide,le_refl,
      ite_true,ite_false,Sites.High.oneTwo,hm,highAssignedExtra,Rat.cast_add,
      Rat.cast_mul,Rat.cast_sub,show ((2:ℚ):ℝ) = 2 by norm_num]
    unfold highMiddle at hmid
    linarith only [hb,hmid]
  refine (high_small_row L rx i h full hp).trans (add_le_add_left
    (add_le_add_left ?_ _) _)
  rw [firstSmall,highSmallRow,firstBonus]
  split
  · exact le_rfl
  next hz =>
    by_cases hh : highCount L i = 1
    · rw [ite_eq_left (show highCount L i ≤ 2 by omega),ite_eq_left hh,ite_eq_left hh]
      linarith only [(firstLower_middle L rx i hy).trans_le (min_le_left _ _)]
    rw [ite_eq_right (show ¬ highCount L i ≤ 2 by omega),ite_eq_right hh]


theorem large_first (i : Fin L.m) (h : usesLarge L rx i) : firstLower L rx i :=
  ⟨h.2.1,h.2.2.1⟩

theorem zero_large (i : Fin L.m) (h : usesLarge L rx i) :
    highZeroExtra L rx i - largeClaim L rx i = (0.845 - (gamma:ℝ))*(1-(L.trial i).z) := by
  have hm := large_first L rx i h
  rw [largeClaim,ite_eq_left h,highZeroExtra,Sites.High.zeroExtra,hm.1,hm.2]
  simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    show ((0.845:ℚ):ℝ) = 0.845 by norm_num,exactRate_cast]
  ring

theorem assigned_large (i : Fin L.m) (h : usesLarge L rx i) :
    highAssignedExtra L rx i ≤ largeClaim L rx i := by
  have hm := large_first L rx i h
  have hg : (0.24:ℝ) ≤ (gamma:ℝ) := by
    exact (show ((0.24:ℚ):ℝ) = 0.24 by norm_num).symm.trans_le (Grid.sc_le (by decide +kernel : (0.24:ℚ) ≤ gamma))
  have ht := mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr (rate_ceiling L i))
  rw [largeClaim,ite_eq_left h,highAssignedExtra,Sites.High.assignedExtra,hm.1,hm.2]
  simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    Rat.cast_div,Rat.cast_add,show ((2:ℚ):ℝ) = 2 by norm_num,
    show ((0.12:ℚ):ℝ) = 0.12 by norm_num,exactRate_cast,show Sites.γ = gamma from rfl]
  linarith only [ht]

def lowerSmallRow (i : Fin L.m) (p : ℝ) :=
  if usesLarge L rx i then
    if highCount L i = 0 then
      (0.845-(gamma:ℝ))*(1-(L.trial i).z) - (Sites.T:ℝ)*smallEx L i
    else (Sites.r:ℝ)*p + (Sites.Astar:ℝ) + firstBonus L i p
  else if firstLower L rx i then firstSmall L rx i p
  else highSmallRow L rx i p

theorem lower_small (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) {p : ℝ} (hp : HighOfferAt L i p) :
    highActual L rx i + (cQ:ℝ)*highSmallInc L i ≤ lowerSmallRow L rx i p +
      largeClaim L rx i + (Sites.c:ℝ)*highM L rx i + (Sites.T:ℝ)*smallEx L i := by
  rw [lowerSmallRow]
  by_cases hu : usesLarge L rx i
  · have hb := first_small L rx i h (large_first L rx i hu) full hp
    rw [ite_eq_left hu]
    rw [firstSmall] at hb
    by_cases hz : highCount L i = 0
    · rw [ite_eq_left hz] at hb ⊢
      linarith only [hb,zero_large L rx i hu]
    rw [ite_eq_right hz] at hb ⊢
    linarith only [hb,assigned_large L rx i hu]
  rw [ite_eq_right hu,largeClaim,ite_eq_right hu,add_zero]
  split
  next hy => exact first_small L rx i h hy full hp
  next => exact high_small_row L rx i h full hp

end Reservations.Assembly
