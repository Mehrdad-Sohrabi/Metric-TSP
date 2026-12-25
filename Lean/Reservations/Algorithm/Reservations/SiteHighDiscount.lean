import Reservations.SiteLowerJoint

/-!
# Returning the full small-member mixed exterior price at high sites (§12)

The ordinary member ledger has already paid the nonmixed bill. The high
comparison allows c_* χ φ₀ j instead. Keep that entire difference, including
the small-excess discount, for activation and restoration.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review Exterior.Controls.Region Reservations.Directed
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highExteriorReturn (i : Fin L.m) :=
  (cStar:ℝ)*chi*Column.phi*smallEx L i -
    (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i))

theorem memberBill_ordered (i : Fin L.m) :
    memberBill L i = (cQ:ℝ)*chi *
      (phiBill (Grid.excess x (smallerEnd L i)) + phiBill (Grid.excess x (largerEnd L i))) := by
  rw [memberBill,smallerEnd,largerEnd]
  split
  · rfl
  rw [add_comm]
  rfl

theorem full_high_exterior (i : Fin L.m) :
    memberBill L i + highExteriorReturn L i + ((Sites.T:ℝ)-(Sites.c:ℝ))*smallEx L i +
      highExteriorExtra L i ≤ (cQ:ℝ)*(chi:ℝ)*(L.excess i + min (L.excess i) 2) := by
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hs : (Sites.T:ℝ)-(Sites.c:ℝ) = (cQ:ℝ)*chi-(cStar:ℝ)*chi*Column.phi := by
    exact_mod_cast (by decide +kernel : Sites.T-Sites.c = cQ*chi-cStar*chi*Column.phi)
  have hlarge := large_member_bill (x := x) (largerEnd L i) (largerEnd_spec L i).2.symm
    (high_large_nn L i)
  have hj := high_small_nn L i
  have he := small_add_large L i
  have hc : largeEx L i + min (largeEx L i) 2 + smallEx L i +
      max 0 (smallEx L i-max 0 (L.excess i-2)) ≤ L.excess i + min (L.excess i) 2 := by
    rcases le_total (L.excess i) 2 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_zero,max_eq_right hj,
        min_eq_left (by linarith only [h,he,hj] : largeEx L i ≤ 2)]
      linarith only [he]
    rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
    rcases le_total (largeEx L i) 2 with h'|h'
    · rw [min_eq_left h',max_eq_right (by linarith only [he,h'] : 0 ≤ smallEx L i-(L.excess i-2))]
      linarith only [he]
    rw [min_eq_right h',max_eq_left (by linarith only [he,h'] : smallEx L i-(L.excess i-2) ≤ 0)]
    linarith only [he]
  rw [memberBill_ordered,highExteriorReturn,highExteriorExtra,hs]
  linarith only [mul_le_mul_of_nonneg_left hc hcc,mul_le_mul_of_nonneg_left hlarge hcc]

def siteReturn (i : Fin L.m) := if highSingle L i then highExteriorReturn L i else 0

def discountedSiteCost (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) (i : Fin L.m) :=
  lowerNetSiteCost L rx p q t l i - siteReturn L i

theorem discounted_price (full : ∀ R, (L.localPlan R).Full)
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l : Fin L.m → ℝ}
    (ht : HighDirections L t)
    (net : ∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      lowerNetSiteCost L rx p q t l i) (i : Fin L.m) :
    siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      discountedSiteCost L rx p q t l i := by
  rw [discountedSiteCost,siteReturn]
  split
  next h =>
    have hcheck := high_target_at L rx i h
    have hsmall := lower_small L rx i h (full _) ((ht i).1 h)
    have hb := full_high_exterior L i
    have hinc := (high_amounts_at L rx i h (full _)).1
    rw [lowerNetSiteCost,ite_eq_left h,siteCharge,← hinc,lowerHighRow,highReserve,
      highSurplus,highUnused]
    linarith only [hcheck,hsmall,hb]
  rw [sub_zero]
  exact net i

theorem discounted_to_gross (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l : Fin L.m → ℝ) {child head rhs : ℝ}
    (bill : atSites L (discountedSiteCost L rx p q t l) - child + head ≤ rhs) :
    atSites L (discountedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - child +
      (head - atSites L (Paths.Global.improvement L)) ≤ rhs := by
  linarith only [bill]

theorem discounted_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∃ l : Fin L.m → ℝ, LargeDirections L rx l ∧ HighFunding L rx l ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i - Paths.Global.improvement L i ≤
      discountedSiteCost L rx p q t l i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (discountedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,hfund,net,_⟩ := lower_joint_price L rx full
  have sites := discounted_price L rx full ht net
  refine ⟨p,hp,h1,q,hq,h2,t,ht,h3,l,hl,hfund,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (discountedSiteCost L rx p q t l) + atSites L (Paths.Global.improvement L) := by
    unfold atSites
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (sites i)) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

end Reservations.Assembly
