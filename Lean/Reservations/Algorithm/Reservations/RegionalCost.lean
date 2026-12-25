import Reservations.HighLinks
import Reservations.ParentSum
import Reservations.Combine

/-!
# Deriving the incidence payment from the selected schedule

Secondary credits are arbitrary real numbers indexed by region and step.
The corresponding component and payment terms are recomputed together.
Every incidence above the current price interval is paid by the global
missing mass at the same shift.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable (L : D.Schedules hx) (r : Fin n) (credit : D.Region → Bands.Region.Step n → ℝ)

def supply (L : D.Schedules hx) (r : Fin n) (credit : D.Region → Bands.Region.Step n → ℝ) :=
  L.payments r credit - atSites L (outsideCharge L)

theorem incidence_price (hc : IsMetric c) :
    (d:ℝ)*L.missing + (mu:ℝ)*gamma*L.exterior - (R:ℝ)*L.counts r credit +
      (supply L r credit + atSites L (outsideCharge L)) + (cQ:ℝ)*L.unpriced ≤
    (d:ℝ)*regionCost hc x r D.u + ((d:ℝ)+share+max (cQ:ℝ) 2.6)*missingMass c x D.u
      + (d:ℝ)*atSites L (Hsite L) := by
  have hd : 0 ≤ (d:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ d)
  have ha : 0 ≤ (share:ℝ)+max (cQ:ℝ) 2.6 := by
    exact add_nonneg (by norm_num [share]) ((by norm_num : (0:ℝ) ≤ 2.6).trans (le_max_right _ _))
  have h := L.incidence r credit
  dsimp only [Incidence.paperRates] at h
  rw [Rat.cast_mul] at h
  unfold supply atSites Hsite
  linear_combination h + (mul_le_mul_of_nonneg_left (regional_le hc hx r D) hd) +
    (mul_le_mul_of_nonneg_left (above_bound hc hx D) hd) +
    (mul_le_mul_of_nonneg_left (above_bound hc hx D) ha)

def evaluate (a : Charges n) : Charges n :=
  {a with deficit := L.missing, flow := L.exterior, comp := L.counts r credit,
          supply := supply L r credit, plus := L.unpriced}

end Reservations.Grid
