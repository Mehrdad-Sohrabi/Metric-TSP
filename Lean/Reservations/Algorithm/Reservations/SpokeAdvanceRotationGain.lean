import Reservations.SpokeAdvanceRotationLimits
import Reservations.SpokeAdvanceMergedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The reversed local gain and the deficit bound needed for both orientations. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 340000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
open Route
variable {Z A : Piece (n+1)} {h : ℝ} {e : Label (n+1)}
  {S : Finset (Fin L.m)} {F' : Fin L.m → Piece (n+1)}
open Bands.Region.Schedule Bypass
variable {r : ℝ} {pay : Fin L.m → ℝ}

structure RightReady (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) : Prop where
  plain : Plain L i
  pieces : ∃ X : L.Anchor i (L.U i) (anchorMass L i),
    ∃ Y : L.Anchor i (L.V i) (anchorMass L i),
      part L (top L i) X.A = Z ∧ part L (top L i) Y.A = Z ∧
      part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A ∧
      ∀ A ∈ L.finalContactsAt i (L.V i),
        part L (splitAt L i h) A = part L (splitAt L i h) Y.A

def gain (L : d.Schedules hx) (i : Fin L.m) (e f g : Label (n+1)) :=
  L.adjustedUnit i * (premiumCap L i e -
    (shortfall L i + anchorFee L i f + anchorFee L i g))

theorem allowance (hi : farClass L i)
    (cost : partnerDeficit L i ≤ Bands.Region.Schedule.high (L.site i) (L.step i)) :
    farRemainder L i ≤ 0.062563 - 3.119 * partnerDeficit L i -
      1.15 * mateDifference x (L.step i) := by
  have hp := (direct_off L hi.1.2.1).1
  rw [farRemainder]
  linarith only [cost,connector_lower L i hp,deficit_parts L i hp,L.memberDeficit_nonneg hx i,
    (L.localPlan _).primary_deficit hx (L.in_plan i) hp,(L.valid i).2.1,(L.valid i).2.2.2,
    savingPair_nonneg L i,Paths.Global.improvement_nn L i]

end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.allowance
