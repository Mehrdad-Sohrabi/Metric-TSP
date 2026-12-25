import Reservations.SitePaper
import Reservations.PathPaperIncidence
import Reservations.LocalPricesPrefix

/-!
# The medium-site and two-small comparisons in the joint price (§§9–12)

Use the very same component credit in the path and incidence ledgers.
Changing both from zero to the witnessed value is an identity, before
any local inequalities are applied. The pair sum then requires the
actual attachment payments for the medium sites and the unresolved
low and one-small high sites. The spoke comparison keeps the manuscript
coefficient 2.70 and the separate remaining-child allowance.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 2400000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) {T K₀ : Finset (Label (n+1))}

theorem witnessed_charge (i : Fin L.m) :
    siteCharge L L.sideCredit i = siteCharge L (fun _ _ => 0) i -
      (Column.R:ℝ)*L.sideCredit (L.site i) (L.step i) := by
  have h := (L.localPlan (L.site i)).incidencePay_eq hx (L.in_plan i)
  change siteY L L.sideCredit i = siteY L (fun _ _ => 0) i +
    (Column.R:ℝ)*L.sideCredit (L.site i) (L.step i) at h
  unfold siteCharge
  rw [h]
  ring

theorem witnessed_counts (r : Fin (n+1)) :
    L.counts r L.sideCredit = L.counts r (fun _ _ => 0) +
      atSites L (fun i => L.sideCredit (L.site i) (L.step i)) := by
  have e := L.by_region (fun R s => R.price * L.sideCredit R s)
  change atSites L (fun i => L.sideCredit (L.site i) (L.step i)) =
    ∑ R, ∑ s ∈ (L.localPlan R).steps, R.price * L.sideCredit R s at e
  rw [e,counts,counts,← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  rw [(L.localPlan R).ledger_count,(L.localPlan R).ledger_count,← mul_sum,
    ← mul_add,add_assoc]
  congr 2
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  by_cases hp : s.increase R = 0
  · have he : L.sideCredit R s = 0 := (L.localPlan R).sideCredit_primary hx hs hp
    simp only [ite_eq_left hp,he,add_zero]
  · simp only [ite_eq_right hp,zero_add]

theorem witnessed_joint (hc : IsMetric c) (links : CommonLinks L K₀)
    (W : Realized L T) (β : ℝ) :
    pairCharges hc L (fun _ _ => 0) +
        (links.path - pathAt hc links W (fun _ _ => 0) β) =
      pairCharges hc L L.sideCredit + (links.path - pathAt hc links W L.sideCredit β) := by
  have he : atSites L (siteCharge L L.sideCredit) =
      atSites L (siteCharge L (fun _ _ => 0)) -
      (Column.R:ℝ)*atSites L (fun i => L.sideCredit (L.site i) (L.step i)) := by
    unfold atSites
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [witnessed_charge]
    ring
  rw [pairCharges_sites,pairCharges_sites,he,pathAt,pathAt,witnessed_counts]
  ring

def highTwoSmall (i : Fin L.m) : Prop :=
  (fH:ℝ) ≤ (L.trial i).z ∧ (L.trial i).left ≤ (y:ℝ) ∧ (L.trial i).right ≤ (y:ℝ)

/-- The only remaining direct site charges belong to low sites and
to high sites with one small member. -/
def jointSiteCost (p : Fin L.m → ℝ) (i : Fin L.m) :=
  if isMedium L i then
    (gamma:ℝ)*p i - 0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2
  else if highTwoSmall L i then 0
  else siteCharge L L.sideCredit i + memberBill L i

def MediumDirections (p : Fin L.m → ℝ) : Prop :=
  (∀ i, ¬ isMedium L i → p i = 0) ∧
  ∀ i, isMedium L i →
    let q := L.localPlan (L.site i)
    (p i = 0 ∧ ¬∃ V, q.canAssign (L.step i) (smallerEnd L i) V) ∨
    ∃ (A : Adjacency D) (portion : Label (n+1) → ℝ), A.parent = L.site i ∧
      A.U = smallerEnd L i ∧ q.canAssign (L.step i) (smallerEnd L i) A.V ∧
      ExactDirection A (p i) portion

theorem joint_sites (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
      ∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i := by
  obtain ⟨p,hp,hzero,dir⟩ := medium_verified L full
  refine ⟨p,⟨hzero,?_⟩,?_⟩
  · intro i hi
    exact (L.localPlan (L.site i)).mediumPool_direction hx (L.in_plan i)
      (smallerEnd_spec L i).1 (dir i hi)
  intro i
  rw [jointSiteCost]
  split
  next h =>
    have hb := hp i h.1 h.2
    unfold mediumTransfer at hb
    rw [witnessed_charge]
    change siteCharge L (fun _ _ => 0) i + memberBill L i ≤
      (Column.R:ℝ)*L.sideCredit (L.site i) (L.step i) + (gamma:ℝ)*p i -
      0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2 at hb
    linarith only [hb]
  next _ =>
    split
    next h =>
      have hh := twoSmall_site_lean L i (full _) h.1 h.2.1 h.2.2
      have hR : (0:ℝ) ≤ Column.R := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.R)
      have hc : 0 ≤ L.sideCredit (L.site i) (L.step i) :=
        ((L.localPlan (L.site i)).sideCredit_bounds hx (L.in_plan i)).1
      rw [witnessed_charge]
      linarith only [hh,mul_nonneg hR hc]
    next _ => exact le_rfl

/-- The head liability is kept as a free argument so the result applies
directly at the exact averaged head cost of the manuscript. -/
theorem joint_price_pointwise (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L p i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (jointSiteCost L p) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,sites⟩ := joint_sites L full
  refine ⟨p,hp,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (jointSiteCost L p) := by
    unfold atSites
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sites i) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

theorem joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (jointSiteCost L p) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨p,hp,_,h⟩ := joint_price_pointwise L full
  exact ⟨p,hp,h⟩

/-- Apply the local prices to the three-tour inequality in Pricing. -/
theorem joint_spokes (full : ∀ R, (L.localPlan R).Full)
    (hc : IsMetric c) (W : Realized L T) :
    ∃ p : Fin L.m → ℝ, MediumDirections L p ∧
    ∀ {K : Finset (Label (n+1))} (links : CommonLinks L K) (B : SpokeInputs W)
      (β H h d Bs Bl : ℝ),
      atSites L (jointSiteCost L p) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) ≤
        allowanceTotal W (guaranteed W hc) + 13.51*tourGain hc W h d Bs +
          1.04*tourGain hc W h d Bl + 2.70*B.gain hc →
      pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
        allowanceTotal W (guaranteed W hc) + 13.51*tourGain hc W h d Bs +
          1.04*tourGain hc W h d Bl + 2.70*B.gain hc := by
  obtain ⟨p,hp,h⟩ := joint_price L full
  exact ⟨p,hp,fun links _ β H _ _ _ _ hs => (h hc links W β H).trans hs⟩

end Reservations.Assembly
