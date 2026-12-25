import Reservations.SiteUnused
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The net charge for placed assignments with additional contacts
The full stopped-tail restoration is removed, including at a member
with other unused attachments to removed neighbors.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar HeadPole
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {Z : SiteRequests L} {C : ChildTrees d}
  (H : Z.Selection) (E : H.plan.Placed C)
  {far : Fin L.m → Piece (n+1) → ℝ} (K : H.Additional C far)
local notation "𝕣" => Fin.last n

include E in
theorem finalValid : FinalCredit C L Z.liveTarget := by
  intro U hu
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  by_cases hr : 𝕣 ∈ U
  · rw [liveTarget,ite_eq_left hr]
    exact ⟨le_rfl,outgoing_floor C L _,Or.inl rfl,fun _ => rfl⟩
  obtain ⟨h₀,_,hh⟩ := H.targetValid E U (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  rw [liveTarget,ite_eq_right hr]
  refine ⟨h₀,?_,hh,fun h => (hr h).elim⟩
  rw [outbound_at C L (L.removal_parent i hi),targetAt_eq Z i hi]
  exact (Z.incoming_bounds i U).2.trans
    ((max_le (H.outgoing_nn i U) (H.assigned_le i hi)).trans (H.outgoing_paid E i U))

theorem stop_eq (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.stopAt far U ↔ H.outgoing i U + far i U = 0 := by
  constructor
  · rintro ⟨j,hj,h⟩
    rwa [← L.no_repeat hj hu]
  exact fun h => ⟨i,hu,h⟩

include K in
theorem muted_net (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    retainedNet C L Z.liveTarget (H.stopAt far) U ≤ H.suppressedAdd far i U -
      (gamma:ℝ)*(H.outgoing i U + far i U + Z.incoming i U/2) := by
  obtain ⟨hf,ho,hb⟩ := K i hu
  by_cases hr : 𝕣 ∈ U
  · have h : H.suppressedAdd far i U = 0 := by simp [suppressedAdd,rootAdd,hr]
    simp only [retainedNet,hr,↓reduceIte,liveTarget,h,HeadSite.surcharge,lt_self_iff_false,
      mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hb gamma_nn]
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  rw [retainedNet,liveTarget,ite_eq_right hr,ite_eq_right hr,targetAt_eq Z i hu,uncharged,
    unspent,muted,suppressedAdd,rootAdd,ite_eq_right hr,H.stop_eq i hu,headAdd,
    HeadT1.rootOrRestore,ite_eq_right hr,outbound_at C L (L.removal_parent i hu)]
  by_cases hz : H.outgoing i U + far i U = 0
  · have hI := (Z.incoming_bounds i U).2.trans (max_le (H.outgoing_nn i U) (H.assigned_le i hu))
    have hi : Z.incoming i U = 0 :=
      le_antisymm (by linarith only [hI,hz,hf]) (Z.incoming_bounds i U).1
    simp [hi,hz,hm,hr,HeadSite.surcharge]
  simp only [hm,hr,hz,not_false_eq_true,true_and,ite_false]
  linarith only [mul_le_mul_of_nonneg_left ho gamma_nn]

include K in
theorem muted_sites (hc : IsMetric c) :
    (∑ U ∈ members c ∩ L.removals,
      arrival hc d.u U * retainedNet C L Z.liveTarget (H.stopAt far) U) ≤
      atSites L (H.suppressedNet far) := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.muted_net K i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.muted_net K i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  rw [suppressedNet,H.ordinary_funded i]
  linarith only [h₁,h₂]

end Reservations.Assembly.SiteRequests.Selection

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed HeadPole
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

theorem suppressed_price {Z : SiteRequests 𝕃} (H : Z.Selection) (E : H.plan.Placed C)
    {far : Fin (𝕃).m → Piece (n+1) → ℝ} (K : H.Additional C far) (β : ℝ) :
    retainedCharge hc hx C ht (H.stopAt far) β - atSites 𝕃 (memberBill 𝕃) ≤
      proposalBalance hc hx C ht β + atSites 𝕃 (H.suppressedNet far) + (R:ℝ)*(𝕃).art := by
  linarith only [retained_price hc hx C ht (H.stopAt far) β,
    retained_surviving hc hx C ht (H.stopAt far) (H.finalValid E) β,
    H.muted_sites K hc,survivor_paid hc hx C ht β]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.suppressed_price
