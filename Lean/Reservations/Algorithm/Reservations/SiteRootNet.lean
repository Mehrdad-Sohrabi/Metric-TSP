import Reservations.SiteRootPayments
import Reservations.SiteNet
import Reservations.JointBill
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Net site budget after the two root directions cancel
The low row uses the exact charges of both members. Every other
row deducts the entire removed-root excess from its restoration
term. The selected covering edges and fixed credit do not change.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def rootRestoration (i : Fin L.m) :=
  (gamma:ℝ)*(HeadT1.refund x (Fin.last n) (L.U i) +
    HeadT1.refund x (Fin.last n) (L.V i))

def rootExcess (x : Vec (n+1)) (U : Piece (n+1)) :=
  if Fin.last n ∈ U then 2*(gamma:ℝ)*Grid.excess x U else 0

theorem restoration_offset (i : Fin L.m) :
    rootRestoration L i + rootExcess x (L.U i) + rootExcess x (L.V i) =
    restorationBill L i := by
  unfold rootRestoration restorationBill rootExcess HeadT1.rootOrRestore HeadT1.refund
  split_ifs <;> ring

def rootNetRemainder (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l w : Fin L.m → ℝ) (i : Fin L.m) :=
  let Z := fundedRequests L p q t l w
  if (L.trial i).z < (k0:ℝ) then residualLow L rx i (q i) +
    Z.rootAdd i (L.U i) + Z.rootAdd i (L.V i)
  else if (L.trial i).z < (fH:ℝ) then
    rootRestoration L i - (gamma:ℝ)*smallEx L i/2 - componentFees L i
  else if (y:ℝ) < largeEx L i then
    residualHigh L rx i (l i) (w i) + highGain L rx i (t i) +
      (rootRestoration L i - highRestoration L rx i)
  else rootRestoration L i

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}
local notation "𝒵" => fundedRequests L p q t l w

theorem SiteRequests.rootAdd_offset (Z : SiteRequests L) (i : Fin L.m) (U : Piece (n+1)) :
    Z.rootAdd i U + rootExcess x U ≤ Z.headAdd i U := by
  have hn : 0 ≤ (chi:ℝ)*HeadSite.surcharge (Grid.excess x U) (Z.incoming i U) :=
    mul_nonneg (by norm_num [chi,mu,rho]) (HeadSite.surcharge_nn _ _)
  by_cases hr : Fin.last n ∈ U
  · simp only [rootAdd,rootExcess,headAdd,HeadT1.rootOrRestore,hr,↓reduceIte]
    linarith only [hn]
  simp [rootAdd,rootExcess,hr]

theorem root_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (ht : HighDirections L t)
    (i : Fin L.m) :
    discountedSiteCost L rx p q t l i + (𝒵).rootNet i - H.fixed E i ≤
      rootNetRemainder L rx p q t l w i := by
  have h := site_net H E full hq ht i
  unfold rootNetRemainder rootNet
  unfold netRemainder headNet highRemainder at h
  dsimp only at h ⊢
  split_ifs at h ⊢ <;> linarith only [h,restoration_offset L i,
    (𝒵).rootAdd_offset i (L.U i),(𝒵).rootAdd_offset i (L.V i)]

theorem root_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (ht : HighDirections L t)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * rootNetRemainder L rx p q t l w i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (discountedSiteCost L rx p q t l i + (𝒵).rootNet i - H.fixed E i) ≤
      spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (root_site_net H E full hq ht i) (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
set_option maxHeartbeats 3000000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
variable {L : D.Schedules hx} {T : Finset (Label (n+1))}

theorem price_root_sites (W : Realized L T) (A : Additional) {Z : SiteRequests L}
    (H : Z.Selection) {C : ChildTrees D} (E : H.plan.Placed C)
    {price other : Fin L.m → ℝ} {head surviving child : ℝ}
    (point : ∀ i, L.price i * (price i + Z.rootNet i - H.fixed E i) ≤ spendable W i + other i)
    (balance : head ≤ surviving + atSites L Z.rootNet)
    (paid : (∑ i, other i) + surviving - child ≤
      13.51*A.split + 1.04*A.later + 2.70*A.spokes) :
    atSites L price - child + head ≤ wholeFunds W A + chargedAmount C L E.credited := by
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib] at h
  rw [wholeFunds_eq,H.fixed_eq E]
  unfold atSites at balance ⊢
  linarith only [h,balance,paid]

#print axioms price_root_sites
end Reservations.Assembly

#print axioms Reservations.Assembly.root_site_price
