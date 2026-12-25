import Reservations.SiteExtraCharge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The actual head charge with supplementary contacts at both poles
Every original direction for an unrequested removed source is suppressed.
At a geometric stop only the restoration price is removed.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} (H : Z.Selection) (C : ChildTrees d)
  (far : Fin L.m → Piece (n+1) → ℝ) (en : Fin L.m → Piece (n+1) → Prop)
local notation "𝕣" => Fin.last n

theorem extra_saving (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (gamma:ℝ)*restorationSaving C L 𝕣 (extraEnabled L en) (H.stopAt far) U =
    H.lowAt far en i U := by
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [saving_eq _ _ _ _ _ _ hm,H.stop_eq i hu,extra_enabled en i hu,lowAt]
  split
  · exact rfl
  exact mul_zero _

theorem extra_refund (hc : IsMetric c) :
    (gamma:ℝ)*restorationTotal C L hc 𝕣 (extraEnabled L en) (H.stopAt far) =
    atSites L (H.lowRefund far en) := by
  rw [restorationTotal,L.sum_removed hc,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,mul_add,H.extra_saving C far en i (U := L.U i) (mem_insert_self _ _),
     H.extra_saving C far en i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))]
  exact rfl

end Reservations.Assembly.SiteRequests.Selection
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 4200000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

def extraCharge {Z : SiteRequests 𝕃} (H : Z.Selection) (far : Fin (𝕃).m → Piece (n+1) → ℝ)
  (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (β : ℝ) :=
  retainedCharge hc hx C ht (extraEnabled 𝕃 en) (H.stopAt far) β -
    atSites 𝕃 (H.lowRefund far en)

def extraBalance (Z : SiteRequests 𝕃)
    (inc : Fin (𝕃).m → Piece (n+1) → ℝ) (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (pair r : Fin (𝕃).m → Piece (n+1) → ℝ) (β : ℝ) :=
  activationBalance hc hx C ht (extraEnabled 𝕃 en) (Z.extraAt pair inc) (rateMap (L:=𝕃) r) β

theorem extra_pair {Z : SiteRequests 𝕃} (H : Z.Selection) (far inc : Fin (𝕃).m → Piece (n+1) → ℝ)
  (en : Fin (𝕃).m → Piece (n+1) → Prop) (pair r : Fin (𝕃).m → Piece (n+1) → ℝ)
    (ha : H.LowAdditional C far inc en pair) (P : pairFound 𝕃 C en pair)
    (hr : rateAllowed (L:=𝕃) r) (bonus : Fin (𝕃).m → ℝ)
    (hb : ∀ i, bonus i ≤ lowBonus r Z inc pair i ((𝕃).U i) + lowBonus r Z inc pair i ((𝕃).V i))
    (β : ℝ) :
    extraCharge hc hx C ht H far en β - atSites 𝕃 (memberBill 𝕃) ≤
    extraBalance hc hx C ht Z inc en pair r β +
      atSites 𝕃 (fun i => H.enabledNet far en (fun i U => inc i U + pair i U) i -
        bonus i - H.lowRefund far en i) + (R:ℝ)*(𝕃).art := by
  have h := active_price hc hx C ht (extraEnabled 𝕃 en) (H.stopAt far) (Z.extraAt pair inc)
    (rateMap (L:=𝕃) r) (H.extra_valid en pair inc far ha P) (rate_allowed r hr) β
  have h' := H.extra_sites far inc en pair r ha hr hc bonus hb
  let b := fun i => H.enabledNet far en (fun i U => inc i U + pair i U) i - bonus i
  have eq : atSites 𝕃 (fun i => b i - H.lowRefund far en i) =
      atSites 𝕃 b - atSites 𝕃 (H.lowRefund far en) := by
    simp only [atSites,mul_sub,sum_sub_distrib]
  dsimp only [b] at eq
  rw [eq,extraCharge,extraBalance]
  linarith only [h,h']

theorem extra_rows {Z : SiteRequests 𝕃} (H : Z.Selection) (far : Fin (𝕃).m → Piece (n+1) → ℝ)
  (en : Fin (𝕃).m → Piece (n+1) → Prop)
    (rev : ReverseCover 𝕃 C) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, StoppedOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤
        extraCharge hc hx C ht H far en β + (gamma:ℝ)*ε := by
  have safe : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
      Stops 𝕟 C 𝕃 hc ht (stoppedLifts 𝕃 𝕣) hn2 ht 𝕣
        (eraseAt (T:=K₀) C 𝕃 𝕣 (extraEnabled 𝕃 en) (H.stopAt far)) z := by
    intro z _
    refine safe_geometric 𝕟 C 𝕃 hc ht 𝕣 hn2 ht _ z ?_
    intro U hs q X ok j b hown hside hw hB hU hLast
    exact Assembly.Stop.region_floor
      (paperHeadsWith_spec 𝕟 (keep := initKeep x 𝕣 (Retention.eta z))
        (htop := initKeep_top x 𝕣 _) (hsingle := initKeep_single x 𝕣 _) C
        (sitePortion (T := K₀) C) ht 𝕣)
      ht hc rev hs (X:=X) ok j b hown hside hw hB hU hLast
  obtain ⟨tab,need,price⟩ := stopped_rows hc hx C ht hn2
    (geometric_bound 𝕟 C 𝕃 hc ht 𝕣 (extraEnabled 𝕃 en) (H.stopAt far) hn2 ht) safe he
  refine ⟨tab,need,fun β => ?_⟩
  refine (price ((𝕃).mixedScore 𝕄) β).trans ?_
  rw [extraCharge,retainedCharge,← H.extra_refund C far en hc]
  unfold siteHeadCharge
  rw [mul_sub]
  exact le_of_eq (by ring)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.extra_pair
#print axioms Reservations.Review.Initial.Access.extra_rows
