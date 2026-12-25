import Reservations.SiteLowDirection
import Reservations.SiteJoint

/-!
# The low-site row in the common payment (§§10–12)

The direct increment and allowance terms at low sites are replaced by
the chosen pool prices, the rational targets and the incidence resources.
The only direct site charges left in this sum are the high sites with
one small member. The directional income, remaining head liability and
attachment gains still have to be paid on a common covering tree.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Laminar Reservations.Review
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def largerEnd (i : Fin L.m) :=
  if (L.trial i).left ≤ (L.trial i).right then (L.step i).V else (L.step i).U

theorem largerEnd_spec (i : Fin L.m) :
    largerEnd L i ∈ (L.step i).ends ∧ cutSum x (largerEnd L i)-2 = largeEx L i := by
  rw [largerEnd,largeEx]
  split
  next h =>
    rw [max_eq_right h]
    exact ⟨mem_insert_of_mem (mem_singleton_self _),rfl⟩
  next h =>
    rw [max_eq_left (le_of_not_ge h)]
    exact ⟨mem_insert_self _ _,rfl⟩

def smallAssigned (i : Fin L.m) :=
  (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i)

def largeAssigned (i : Fin L.m) :=
  (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i)

def lowMixed (i : Fin L.m) :=
  Sites.Low.isMixed (smallAssigned L i) (exactLarge L rx i)

/-- The net cost of the two chosen pools after accounting for the
assigned-member estimates and the single possible surcharge F. -/
def lowContactCost (i : Fin L.m) (p : Piece (n+1) → ℝ) :=
  let q := L.localPlan (L.site i)
  let s := L.step i
  let m := lowMixed L rx i
  let a := smallAssigned L i
  q.grossLow s s.U m (p s.U) + q.grossLow s s.V m (p s.V) + q.sideSurcharge s s.V -
    (q.baseLow s s.U a m + q.baseLow s s.V a m)

/-- A low-site target with the actual assigned contacts. The correction
to the member prices occurs here once and the fixed credit is separate. -/
def lowRow (i : Fin L.m) (p : Piece (n+1) → ℝ) :=
  let a := smallAssigned L i
  let b := largeAssigned L i
  lowRequest L rx a b i + lowContactCost L rx i p - siteY L L.sideCredit i -
    unusedFixed L i - lowMargin L rx a i + (memberBill L i - lowMembers L rx a i)

/-- Chosen mass for each of the two members. Other children use zero. -/
def LowDirections (p : Fin L.m → Piece (n+1) → ℝ) : Prop :=
  ∀ i, (¬ (L.trial i).z < (k0:ℝ) → p i = (fun _ => 0)) ∧
    ((L.trial i).z < (k0:ℝ) →
      (∀ U ∈ (L.step i).ends, (L.localPlan (L.site i)).LowDirection (L.step i) U (p i U)) ∧
      (∀ U, U ∉ (L.step i).ends → p i U = 0) ∧
      (cQ:ℝ)*siteIncrement L i ≤ lowContactCost L rx i (p i))

theorem low_directions (full : ∀ R, (L.localPlan R).Full) :
    ∃ p, LowDirections L rx p := by
  have single (i : Fin L.m) : ∃ p : Piece (n+1) → ℝ,
      (¬ (L.trial i).z < (k0:ℝ) → p = (fun _ => 0)) ∧
      ((L.trial i).z < (k0:ℝ) →
        (∀ U ∈ (L.step i).ends, (L.localPlan (L.site i)).LowDirection (L.step i) U (p U)) ∧
        (∀ U, U ∉ (L.step i).ends → p U = 0) ∧
        (cQ:ℝ)*siteIncrement L i ≤ lowContactCost L rx i p) := by
    by_cases hz : (L.trial i).z < (k0:ℝ)
    · obtain ⟨p,hp,h0,h⟩ := (L.localPlan (L.site i)).low_two_directions hx (full _)
        (L.in_plan i) hz
      refine ⟨p,fun hn => (hn hz).elim,fun _ => ⟨hp,h0,?_⟩⟩
      have he := h (smallAssigned L i) (lowMixed L rx i)
      unfold lowContactCost siteIncrement
      dsimp only
      linarith only [he]
    exact ⟨fun _ => 0,fun _ => rfl,fun h => (hz h).elim⟩
  choose p hp using single
  exact ⟨p,hp⟩

theorem low_row (p : Fin L.m → Piece (n+1) → ℝ) (hp : LowDirections L rx p)
    (i : Fin L.m) (hz : (L.trial i).z < (k0:ℝ)) :
    siteCharge L L.sideCredit i + memberBill L i < lowRow L rx i (p i) := by
  have h := low_price L rx L.sideCredit i hz (smallAssigned L i) (largeAssigned L i)
  have hinc := ((hp i).2 hz).2.2
  unfold lowNet at h
  unfold lowRow
  dsimp only
  linarith only [h,hinc]

def resolvedSiteCost (r : Fin L.m → ℝ) (p : Fin L.m → Piece (n+1) → ℝ) (i : Fin L.m) :=
  if (L.trial i).z < (k0:ℝ) then lowRow L rx i (p i) else jointSiteCost L r i

/-- The chosen medium and low site directions, together with the
joint price on the same steps. The remaining head term is arbitrary. -/
theorem low_joint_price (full : ∀ R, (L.localPlan R).Full) :
    ∃ r : Fin L.m → ℝ, MediumDirections L r ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ jointSiteCost L r i) ∧
    ∃ p : Fin L.m → Piece (n+1) → ℝ, LowDirections L rx p ∧
    (∀ i, siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx r p i) ∧
    ∀ (hc : IsMetric c) {K : Finset (Label (n+1))} (links : CommonLinks L K)
      {T' : Finset (Label (n+1))} (W : Realized L T') (β H : ℝ),
    pairCharges hc L (fun _ _ => 0) + (links.path - pathAt hc links W (fun _ _ => 0) β) + H ≤
      atSites L (resolvedSiteCost L rx r p) - Reservations.Directed.childRoom hc L +
        (links.path - pathAt hc links W L.sideCredit β) + (H - atSites L (memberBill L)) := by
  obtain ⟨r,hr,medium⟩ := joint_sites L full
  obtain ⟨p,hp⟩ := low_directions L rx full
  have sites (i) : siteCharge L L.sideCredit i + memberBill L i ≤ resolvedSiteCost L rx r p i := by
    rw [resolvedSiteCost]
    split
    next hz => exact (low_row L rx p hp i hz).le
    next _ => exact medium i
  refine ⟨r,hr,medium,p,hp,sites,?_⟩
  intro hc K links T' W β H
  have h : atSites L (siteCharge L L.sideCredit) + atSites L (memberBill L) ≤
      atSites L (resolvedSiteCost L rx r p) := by
    unfold atSites
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (sites i) (sitePrice_nonneg L i)
  rw [witnessed_joint,pairCharges_sites]
  linarith only [h]

end Reservations.Assembly
