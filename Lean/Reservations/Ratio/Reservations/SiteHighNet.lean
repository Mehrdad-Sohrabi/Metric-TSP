import Reservations.SiteHighFunded
import Reservations.SiteHighLarge

/-!
# The net joint row after the path improvement and the lower large-member pool

At primary sites in the first branch where both members stop, take the large pool
prescribed below one half. Its price and the unused allowance pay the claim.
The remaining reserve and common surplus are recorded explicitly. The net row
already subtracts the path improvement, so the head comparison must not deduct
it a second time.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def usesLarge (i : Fin L.m) : Prop :=
  highSingle L i ∧ highLower L rx i = true ∧ highSecond L i = false ∧
    (L.step i).increase (L.site i) = 0 ∧ 0 < (L.localPlan (L.site i)).D ∧
    Bands.Region.Schedule.mateDifference x (L.step i) ≤ (L.trial i).z

def largeClaim (i : Fin L.m) : ℝ :=
  if usesLarge L rx i then (gamma:ℝ)*(1-(L.trial i).z) else 0

def LargeDirections (l : Fin L.m → ℝ) : Prop :=
  ∀ i, (usesLarge L rx i →
    (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) (l i) ∧
    (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*l i) ∧
    (¬ usesLarge L rx i → l i = 0)

theorem large_directions : ∃ l, LargeDirections L rx l := by
  have single (i : Fin L.m) : ∃ p : ℝ, (usesLarge L rx i →
      (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) p ∧
      (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*p) ∧
      (¬ usesLarge L rx i → p = 0) := by
    by_cases h : usesLarge L rx i
    · obtain ⟨p,hp⟩ := large_pool_at L rx i h.1 h.2.1
      exact ⟨p,fun _ => hp,fun he => (he h).elim⟩
    exact ⟨0,fun he => (h he).elim,fun _ => rfl⟩
  choose l hl using single
  exact ⟨l,hl⟩

def highReserve (i : Fin L.m) (u : ℝ) :=
  highUnused L rx i + (gamma:ℝ)*u - largeClaim L rx i

def HighFunding (l : Fin L.m → ℝ) : Prop :=
  ∀ i, highSingle L i → 0 ≤ highSurplus L rx i ∧ 0 ≤ highReserve L rx i (l i) ∧
    0 ≤ highUnused L rx i ∧ 0 ≤ highExteriorExtra L i

theorem high_funding (full : ∀ R, (L.localPlan R).Full)
    {l : Fin L.m → ℝ} (hl : LargeDirections L rx l) : HighFunding L rx l := by
  intro i hi
  have hu := highUnused_nn L rx i hi (full _)
  refine ⟨highSurplus_nn L rx i (full _),?_,hu,?_⟩
  · rw [highReserve,largeClaim]
    split
    next h => exact sub_nonneg.mpr ((hl i).1 h).2
    next h => rw [(hl i).2 h,mul_zero,add_zero,sub_zero]; exact hu
  · exact mul_nonneg (Grid.sc_le (by decide +kernel : 0 ≤ cQ*chi) |>.trans_eq
      (Rat.cast_mul ..)) (le_max_left _ _)

def fundedHighRow (i : Fin L.m) (t l : ℝ) :=
  highSmallRow L rx i t - largeClaim L rx i + (gamma:ℝ)*l + highImprovement L rx i +
    highOutstanding L rx i - componentFees L i - highSurplus L rx i -
    highReserve L rx i l - highExteriorExtra L i - 0.000000200

def netSiteCost (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) :=
  if highSingle L i then fundedHighRow L rx i (t i) (l i)
  else allSiteCost L rx p q t i - Paths.Global.improvement L i

theorem netCost_eq (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) :
    netSiteCost L rx p q t l i = allSiteCost L rx p q t i - Paths.Global.improvement L i := by
  rw [netSiteCost]
  split
  next h =>
    have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans h.1
    rw [allSiteCost,ite_eq_right hk.not_gt,ite_eq_right h.1.not_gt,ite_eq_left h.2,
      net_high_row,fundedHighRow,highReserve]
    ring
  next => rfl

theorem net_to_gross (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) {child head rhs : ℝ}
    (bill : atSites L (netSiteCost L rx p q t l) - child + head ≤ rhs) :
    atSites L (allSiteCost L rx p q t) - child +
      (head - atSites L (Paths.Global.improvement L)) ≤ rhs := by
  have h : atSites L (netSiteCost L rx p q t l) =
      atSites L (allSiteCost L rx p q t) - atSites L (Paths.Global.improvement L) := by
    unfold atSites
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [netCost_eq,mul_sub]
  linarith only [bill,h]

theorem funded_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∃ l : Fin L.m → ℝ, LargeDirections L rx l ∧ HighFunding L rx l ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      netSiteCost L rx p q t l i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (allSiteCost L rx p q t) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,h1,q,hq,h2,t,ht,h3,total⟩ := high_joint_price L rx full
  obtain ⟨l,hl⟩ := large_directions L rx
  refine ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,high_funding L rx full hl,?_,total⟩
  intro i
  rw [netCost_eq]
  linarith only [h3 i]

end Reservations.Assembly
