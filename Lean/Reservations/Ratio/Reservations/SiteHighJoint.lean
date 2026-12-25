import Reservations.SiteHighPrice

/-!
# All site classes of the joint comparison (pair:payment)

The summed price now contains only the explicit low, medium and high
rows and the separate child allowance. Each row uses the same witnessed
secondary credit and the chosen pools of the actual schedule. Proving
that the remaining directional, path, split and spoke savings meet this
sum is a separate obligation.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def HighDirections (t : Fin L.m → ℝ) : Prop :=
  ∀ i, (highSingle L i → HighOfferAt L i (t i)) ∧ (¬ highSingle L i → t i = 0)

theorem high_directions (full : ∀ R, (L.localPlan R).Full) :
    ∃ t, HighDirections L t := by
  have hh (i : Fin L.m) : ∃ t : ℝ, (highSingle L i → HighOfferAt L i t) ∧
      (¬ highSingle L i → t = 0) := by
    by_cases h : highSingle L i
    · obtain ⟨t,ht⟩ := (L.localPlan (L.site i)).high_offer hx (full _) (L.in_plan i)
        (high_pair L i h)
      exact ⟨t,fun _ => ht,fun hn => (hn h).elim⟩
    exact ⟨0,fun hi => (h hi).elim,fun _ => rfl⟩
  choose t ht using hh
  exact ⟨t,ht⟩

def allSiteCost (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t : Fin L.m → ℝ) (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then lowRow L rx i (q i)
  else if (L.trial i).z < (fH:ℝ) then
    (gamma:ℝ)*p i - 0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2
  else if (y:ℝ) < largeEx L i then highRow L rx i (t i)
  else 0

theorem all_site_prices (full : ∀ R, (L.localPlan R).Full)
    {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t : Fin L.m → ℝ}
    (prior : ∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i)
    (ht : HighDirections L t) (i : Fin L.m) :
    siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i := by
  have hh := prior i
  rw [allSiteCost]
  rw [resolvedSiteCost] at hh
  by_cases hz : (L.trial i).z < (k0:ℝ)
  · rw [ite_eq_left hz] at hh ⊢
    exact hh
  rw [ite_eq_right hz] at hh ⊢
  rw [jointSiteCost] at hh
  by_cases hm : (L.trial i).z < (fH:ℝ)
  · rw [ite_eq_left hm]
    rw [ite_eq_left (show isMedium L i from ⟨not_lt.mp hz,hm⟩)] at hh
    exact hh
  rw [ite_eq_right hm]
  by_cases hl : (y:ℝ) < largeEx L i
  · have hs : highSingle L i := ⟨not_lt.mp hm,hl⟩
    rw [ite_eq_left hl]
    exact (high_row L rx i hs (full _) ((ht i).1 hs)).le
  have hb := max_le_iff.mp (not_lt.mp hl)
  have hs : highTwoSmall L i := ⟨not_lt.mp hm,hb⟩
  rw [ite_eq_right (show ¬isMedium L i from fun h => hm h.2),ite_eq_left hs] at hh
  rw [ite_eq_right hl]
  exact hh

theorem high_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∃ q : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx q ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx p q i) ∧
    ∃ t : Fin L.m → ℝ, HighDirections L t ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ allSiteCost L rx p q t i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (allSiteCost L rx p q t) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,medium,q,hq,prior,_⟩ := low_joint_price L rx full
  obtain ⟨t,ht⟩ := high_directions L full
  have sites := all_site_prices L rx full prior ht
  refine ⟨p,hp,medium,q,hq,prior,t,ht,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (allSiteCost L rx p q t) := by
    unfold atSites
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sites i) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

end Reservations.Assembly
