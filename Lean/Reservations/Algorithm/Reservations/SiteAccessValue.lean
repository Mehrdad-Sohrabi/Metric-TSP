import Reservations.SiteAccessChoice
import Reservations.SiteMaskedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Pricing the reserved pair orientation at its true source and target
A root at either endpoint can pay the entire mate half-credit.
Otherwise the nonroot receiving member uses its incoming bound.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 4000000
set_option maxRecDepth 5900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} {C : ChildTrees d} (rx : RationalData x)
  (H : Z.Selection) {far : Fin L.m → Piece (n+1) → ℝ} (K : H.Additional C far)
  (cap : H.PairCap far (pairPortion L rx))
local notation "𝕣" => Fin.last n
local notation "𝕘" => activated L rx
local notation "𝕡" => pairPortion L rx
local notation "𝕖" => enabled L rx

def pairDue (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∈ U then 𝕡 i (L.U i) + 𝕡 i (L.V i)
  else if 𝕣 ∈ largerEnd L i then 0 else 𝕡 i U

theorem due_total (i : Fin L.m) : 𝕡 i (L.U i) + 𝕡 i (L.V i) ≤
    pairDue (L:=L) rx i (L.U i) + pairDue (L:=L) rx i (L.V i) := by
  have h₁ := (pairPortion_bounds L rx i (L.U i)).1
  have h₂ := (pairPortion_bounds L rx i (L.V i)).1
  have h : 𝕣 ∈ largerEnd L i → 𝕣 ∈ L.U i ∨ 𝕣 ∈ L.V i := by
    intro hr
    have he := (largerEnd_spec L i).1
    rcases mem_insert.mp he with he|he
    · rw [he] at hr; exact Or.inl hr
    rw [mem_singleton.mp he] at hr; exact Or.inr hr
  unfold pairDue
  split_ifs <;> first | linarith only [h₁,h₂] | tauto

theorem surcharge_mono (e : ℝ) {m M : ℝ} (h : m ≤ M) :
    HeadSite.surcharge e m ≤ HeadSite.surcharge e M := by
  unfold HeadSite.surcharge
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _ | linarith

include K cap in
theorem enabled_le (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    retainedNet C L (Z.pairAt rx) 𝕘 (H.stopAt far) U ≤ H.enabledAdd far 𝕖 𝕡 i U -
      (gamma:ℝ)*(H.outgoing i U + far i U + Z.incoming i U/2 + pairDue (L:=L) rx i U/2) := by
  obtain ⟨hf,ho,_⟩ := K i hu
  have hb := (cap i hu).1
  by_cases hr : 𝕣 ∈ U
  · simp only [retainedNet,hr,↓reduceIte,enabledAdd,pairAt_eq rx Z i hu,pairIncoming,
      HeadSite.surcharge,lt_self_iff_false,mul_zero,add_zero,pairDue]
    linarith only [mul_le_mul_of_nonneg_left hb gamma_nn]
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  have hpay : Z.pairIncoming rx i U ≤ Z.incoming i U + 𝕡 i U := by
    rw [pairIncoming,ite_eq_right hr]
    exact add_le_add le_rfl (by split; exacts [(pairPortion_bounds L rx i U).1,le_rfl])
  have hc : 0 ≤ (chi:ℝ) := by norm_num [chi,mu,rho]
  have hs := mul_le_mul_of_nonneg_left (surcharge_mono (Grid.excess x U) hpay) hc
  have hh : Z.pairIncoming rx i U = Z.incoming i U + pairDue (L:=L) rx i U := by
    rw [pairIncoming,pairDue,ite_eq_right hr,ite_eq_right hr]
  rw [retainedNet,pairAt_eq rx Z i hu,ite_eq_right hr,uncharged,unspent,muted,
    H.stop_eq i hu,activated_iff L rx i hu,enabledAdd,ite_eq_right hr,
    HeadSite.outbound_at C L (L.removal_parent i hu)]
  simp only [hm,hr,not_false_eq_true,true_and]
  have he := congrArg (fun a => (gamma:ℝ)*a) hh
  by_cases hz : H.outgoing i U + far i U = 0 ∧ ¬𝕖 i U
  · simp only [hz,not_false_eq_true,true_and,ite_true]
    linarith only [he,hs,congrArg (fun a => (gamma:ℝ)*a) hz.1]
  simp only [hz,ite_false]
  linarith only [he,hs,mul_le_mul_of_nonneg_left ho gamma_nn]

include K cap in
theorem enabled_sites (hc : IsMetric c) :
    (∑ U ∈ members c ∩ L.removals,
      arrival hc d.u U * retainedNet C L (Z.pairAt rx) 𝕘 (H.stopAt far) U) ≤
      atSites L (H.enabledNet far 𝕖 𝕡) := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.enabled_le rx K cap i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.enabled_le rx K cap i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  rw [enabledNet,H.ordinary_funded i]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (due_total (L:=L) rx i) gamma_nn]

end Reservations.Assembly.SiteRequests.Selection

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed HeadPole
open Laminar.HeadSite.Access
set_option maxHeartbeats 3800000
set_option maxRecDepth 5700
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

theorem enabled_price (rx : RationalData x) {Z : SiteRequests 𝕃} (H : Z.Selection)
    (E : H.plan.Placed C) {a : Fin (𝕃).m → ℝ} (ha : FarDirections 𝕃 a)
    (K : H.Additional C (farPortion 𝕃 a)) (P : pairCovered 𝕃 rx C) (β : ℝ) :
    retainedCharge hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β -
      atSites 𝕃 (memberBill 𝕃) ≤ proposalBalance hc hx C ht β +
      atSites 𝕃 (H.enabledNet (farPortion 𝕃 a) (enabled 𝕃 rx) (pairPortion 𝕃 rx)) +
      (R:ℝ)*(𝕃).art := by
  have hcap := H.cap_pair rx E ha
  linarith only [retained_price hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a)) β,
    retained_surviving hc hx C ht (activated 𝕃 rx) (H.stopAt (farPortion 𝕃 a))
      (H.enabled_valid rx E hcap P) β,
    H.enabled_sites rx K hcap hc,survivor_paid hc hx C ht β]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.enabled_price
