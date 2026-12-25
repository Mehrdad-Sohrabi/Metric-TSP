import Reservations.SiteHighLower

/-!
# Joint comparison with the first lower branch charged at the actual count

The net price below one half uses no middle bonus in the two-assignment
case. Where both members stop, the large pool and unused allowance pay the
extra claim. With no assignment the farthest-contact requirement is reduced
to (0.845−γ)(1−z).
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 2100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def lowerHighRow (i : Fin L.m) (t l : ℝ) :=
  lowerSmallRow L rx i t + (gamma:ℝ)*l + highImprovement L rx i +
    highOutstanding L rx i - componentFees L i - highSurplus L rx i -
    highReserve L rx i l - highExteriorExtra L i - 0.000000200

def lowerNetSiteCost (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) :=
  if highSingle L i then lowerHighRow L rx i (t i) (l i)
  else allSiteCost L rx p q t i - Paths.Global.improvement L i

theorem lower_high_row (i : Fin L.m) (h : highSingle L i)
    (full : (L.localPlan (L.site i)).Full) {t : ℝ} (ht : HighOfferAt L i t) (l : ℝ) :
    siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i <
      lowerHighRow L rx i t l := by
  have hcheck := high_target_at L rx i h
  have hsmall := lower_small L rx i h full ht
  have hb := high_exterior L i
  have hinc := (high_amounts_at L rx i h full).1
  rw [siteCharge,← hinc,lowerHighRow,highReserve,highSurplus,highUnused]
  linarith only [hcheck,hsmall,hb]

theorem lower_to_gross (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) {child head rhs : ℝ}
    (bill : atSites L (lowerNetSiteCost L rx p q t l) - child + head ≤ rhs) :
    atSites L (lowerNetSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - child +
      (head - atSites L (Paths.Global.improvement L)) ≤ rhs := by
  linarith only [bill]

theorem lower_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∃ l : Fin L.m → ℝ, LargeDirections L rx l ∧ HighFunding L rx l ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      lowerNetSiteCost L rx p q t l i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (lowerNetSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,hfund,_,_⟩ := funded_joint_price L rx full
  have sites (i : Fin L.m) :
      siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      lowerNetSiteCost L rx p q t l i := by
    rw [lowerNetSiteCost]
    split
    next h => exact (lower_high_row L rx i h (full _) ((ht i).1 h) _).le
    next => linarith only [h3 i]
  refine ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,hfund,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (lowerNetSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) := by
    unfold atSites
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (sites i)) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

end Reservations.Assembly
