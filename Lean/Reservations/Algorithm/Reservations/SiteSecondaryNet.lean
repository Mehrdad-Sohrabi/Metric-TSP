import Reservations.SiteSecondaryReady

/-! # Net price remaining after the actual secondary direction (§12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def secondarySmall (i : Fin L.m) (p : ℝ) :=
  if highCount L i = 0 then -(Sites.T:ℝ)*smallEx L i
  else (Sites.r:ℝ)*p + (Sites.Astar:ℝ) - (gamma:ℝ)*y/2 +
    if firstLower L rx i then firstBonus L i p
    else if highCount L i ≤ 2 then
      highMiddle L rx i - (Sites.T:ℝ)*smallEx L i - (gamma:ℝ)*((Sites.U:ℝ)-p)/2 -
        (if highCount L i = 1 then (Sites.c:ℝ)*Sites.U else 0)
    else 0

theorem secondary_small_row {w : Fin L.m → ℝ} (hp : SecondaryPaid L rx w)
    {i : Fin L.m} (hi : firstSecondary L i) (t : ℝ) :
    lowerSmallRow L rx i t - highSurplus L rx i ≤
      secondarySmall L rx i t + (gamma:ℝ)*w i := by
  have hn : ¬ usesLarge L rx i := fun h => hi.2.2 h.2.2.2.1
  obtain ⟨h0,h1⟩ := hp i hi
  rw [lowerSmallRow,ite_eq_right hn,secondarySmall]
  by_cases hz : highCount L i = 0
  · rw [ite_eq_left hz]
    split
    · rw [firstSmall,ite_eq_left hz]
      linarith only [h0]
    · rw [highSmallRow,ite_eq_left hz]
      linarith only [h0]
  rw [ite_eq_right hz]
  by_cases hf : firstLower L rx i
  · rw [ite_eq_left hf,firstSmall,ite_eq_right hz,ite_eq_left hf]
    linarith only [h1]
  rw [ite_eq_right hf,highSmallRow,ite_eq_right hz,ite_eq_right hf]
  linarith only [h1]

theorem secondary_net {w l : Fin L.m → ℝ} (hp : SecondaryPaid L rx w)
    (hl : LargeDirections L rx l) {i : Fin L.m} (hi : firstSecondary L i)
    (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ) (t : Fin L.m → ℝ) :
    lowerNetSiteCost L rx p q t l i ≤
      secondarySmall L rx i (t i) + (gamma:ℝ)*w i + highImprovement L rx i -
        componentFees L i - highUnused L rx i - highExteriorExtra L i - 0.000000200 := by
  have hn : ¬ usesLarge L rx i := fun h => hi.2.2 h.2.2.2.1
  have ho : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,hi.2.1]
  rw [lowerNetSiteCost,ite_eq_left hi.1,lowerHighRow,highReserve,largeClaim,ite_eq_right hn,
    (hl i).2 hn,ho]
  linarith only [secondary_small_row L rx hp hi (t i)]

end Reservations.Assembly
