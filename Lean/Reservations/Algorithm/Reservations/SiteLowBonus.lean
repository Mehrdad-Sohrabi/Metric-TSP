import Reservations.SiteCountPrice
import Reservations.SiteBonusEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Activation and reimbursement for low pairs with two assigned small members (§12)

The charges at both ends use the same assigned column of the head table.
At direct sites the resulting price leaves 0.024 in addition to the
component fees. At other sites only the specific small-rate balance remains.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
set_option maxHeartbeats 1200000
set_option maxRecDepth 6900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} (rx : RationalData x)
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

def lowPairUsed (L : D.Schedules hx) (i : Fin L.m) :=
  (L.trial i).z < (k0:ℝ) ∧ bothAssigned L i

def siteGain (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (u : ℝ) (q : Piece (n+1) → ℝ) :=
  if lowPairUsed L i then pairActivation L rx i q else assignedGain L rx i u

theorem low_bonus_one {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} {j : ℚ} (he : cutSum x U-2 = (j:ℝ))
    (hj : 0 ≤ j) (hy : j ≤ Sites.y)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ)) :
    activatedLow j (q i U) ≤
      Selection.activatedBonus rx (bonusRate L rx) (𝒵) i U := by
  have hz' : cutSum x U-2 ≤ (Sites.yPlus:ℝ) := he.trans_le ((Rat.cast_le.mpr hy).trans y_le_plus)
  have hm := (low_incoming p q t l w hz hz').trans
    (le_add_of_nonneg_right (pairPortion_bounds L rx i U).1)
  have ha : 0 ≤ (Sites.Low.assignedCoeff j:ℝ) :=
    Rat.cast_nonneg.mpr (Sites.Low.bonus_bounds hj).2.2.1
  rw [Selection.activatedBonus,hr,endpoint_excess x U he (Rat.cast_nonneg.mpr hj)]
  refine active_to_gain ha (fun h => ?_) hm
  have hk : 0.24 ≤ j := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [show ((0.24:ℚ):ℝ) = 0.24 by norm_num]
    exact h.le
  rw [(Sites.Low.lookup_out hk).2,Rat.cast_zero]

theorem low_pair_gain {i : Fin L.m} (h : lowPairUsed L i) :
    pairActivation L rx i (q i) ≤
      Selection.activatedBonus rx (bonusRate L rx) (𝒵) i (L.U i) +
      Selection.activatedBonus rx (bonusRate L rx) (𝒵) i (L.V i) := by
  have hn : ¬ highSingle L i := fun hi => h.1.not_ge (Incidence.paperPolicy.ordered'.trans hi.1)
  obtain ⟨_,_,hj,hy,he,_⟩ := low_domain L rx i h.1
  have hl : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact h.2.1
  rw [pairActivation,ends_permute L i (Selection.activatedBonus rx (bonusRate L rx) (𝒵) i)]
  refine add_le_add (low_bonus_one rx h.1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy ?_)
    (low_bonus_one rx h.1 ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm)
      (hj.trans he) hl ?_)
  · rw [bonusRate,ite_eq_right hn,ite_eq_left h.1,ite_eq_left rfl]
  rw [bonusRate,ite_eq_right hn,ite_eq_left h.1,ite_eq_right (smaller_ne_larger L i).symm]

theorem siteGain_bound (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (l w : Fin L.m → ℝ) (ht : HighDirections L t) (i : Fin L.m) :
    siteGain L rx i (t i) (q i) ≤
      Selection.activatedBonus rx (bonusRate L rx) (fundedRequests L p q t l w) i (L.U i) +
      Selection.activatedBonus rx (bonusRate L rx) (fundedRequests L p q t l w) i (L.V i) := by
  rw [siteGain]
  split
  next h => exact low_pair_gain rx h
  exact assignedGain_bound rx p q l w ht i

def pricedRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) :=
  if lowPairUsed L i then
    if lowDirect L i then -0.024 - componentFees L i else afterAssigned L rx i
  else countedRemainder rx H a i

variable {rx}

theorem priced_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w) (i : Fin L.m) :
    countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i)) - H.fixed E i ≤ pricedRemainder rx H a i := by
  rw [siteGain,pricedRemainder]
  by_cases h : lowPairUsed L i
  · have hn : ¬upperPair L rx i := fun hi =>
      h.1.not_ge (Incidence.paperPolicy.ordered'.trans hi.1.1)
    rw [ite_eq_left h,ite_eq_left h,H.net_without_mate ha hn,countedSiteCost]
    have hroot := root_site_net H E full hq ht i
    have hs := H.suppressed_net_le ha i
    have hg := mul_nonneg gamma_nn (ha i).1
    split
    next hd =>
      linarith only [hroot,hs,hg,assignedSurplus_nn L rx i,secondSurplus_nn L i,
        root_assigned_direct full hq p t l w h.1 h.2 hd]
    linarith only [hroot,hs,hg,assignedSurplus_nn L rx i,secondSurplus_nn L i,
      root_assigned_remainder full hq p t l w h.1 h.2]
  rw [ite_eq_right h,ite_eq_right h]
  exact counted_site_net H E ha full hp hq ht hl hw secondary i

theorem priced_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * pricedRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i)) - H.fixed E i) ≤ spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (priced_site_net H E ha full hp hq ht hl hw secondary i)
    (sitePrice_nonneg L i)).trans (budget i)

end Reservations.Assembly

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 980000
set_option maxRecDepth 6700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
variable (rx : RationalData x)


theorem priced_pair {p : Fin (𝕃).m → ℝ} {q : Fin (𝕃).m → Piece (n+1) → ℝ}
    {t l w : Fin (𝕃).m → ℝ} (H : (fundedRequests 𝕃 p q t l w).Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (hT : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w) (β : ℝ) :
    retainedCharge hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β -
      atSites 𝕃 (memberBill 𝕃) ≤ pairedBalance hc hx C ht rx (fundedRequests 𝕃 p q t l w) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        siteGain 𝕃 rx i (t i) (q i)) + (R:ℝ)*(𝕃).art := by
  exact bonus_price hc hx C ht rx H E (far_compatible H hT hw ha) K P (bonusRate 𝕃 rx)
    (fun i U _ => bonusRate_range 𝕃 rx i U) (fun i => siteGain 𝕃 rx i (t i) (q i))
    (fun i => siteGain_bound rx p q l w hT i) β

theorem priced_rows {p : Fin (𝕃).m → ℝ} {q : Fin (𝕃).m → Piece (n+1) → ℝ}
    {t l w : Fin (𝕃).m → ℝ} (H : (fundedRequests 𝕃 p q t l w).Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C)
    (hT : HighDirections 𝕃 t) (hw : WitnessDirections 𝕃 w) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SmallerOpen hc hx C ht hn2 tab ∧ ∀ β,
      headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β - atSites 𝕃 (memberBill 𝕃) ≤
      pairedBalance hc hx C ht rx (fundedRequests 𝕃 p q t l w) β +
      atSites 𝕃 (fun i => H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx) i -
        siteGain 𝕃 rx i (t i) (q i)) + (R:ℝ)*(𝕃).art + (gamma:ℝ)*ε := by
  obtain ⟨tab,h,h'⟩ := retained_rows hc hx C ht hn2 (activated 𝕃 rx)
    (H.stopAt (farPortion 𝕃 a)) he
  exact ⟨tab,h,fun β => by
    refine (sub_le_sub (h' β) (le_refl (atSites 𝕃 (memberBill 𝕃)))).trans ?_
    rw [add_sub_right_comm]
    exact add_le_add (priced_pair hc hx C ht rx H E ha K P hT hw β) le_rfl⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.priced_rows
