import Reservations.SpokeAdvanceBypassPieces
import Reservations.SiteNextAutomatic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The tested deficit for anchors in a common top component

A common top piece implies that every contact of either member was
preserved to the end of the removal list. The only remaining deficit
is the LP mass above the band. This applies to either orientation.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}

namespace Bypass

theorem all_paid (hu : U ∈ (L.step i).ends) (own : AllIn L i t U A) :
    pairSum x U (L.C i) - ∑ e ∈ L.finalLabels i U, x e ≤
      Bands.Region.Schedule.high (L.site i) (L.step i) := by
  let R := L.site i
  let s := L.step i
  have ha := L.avail i
  have sub := ha.C_sub.trans (s.rest_sub.trans ha.sub)
  have hc : (∑ V ∈ L.finalContactsAt i U, R.link U V) = ∑ V ∈ s.C, R.link U V := by
    refine sum_subset ((L.final_sub _ _).trans (filter_subset _ _)) fun V hv no => ?_
    apply R.link_zero
    intro edge
    have h : V ∈ L.contactsAt i U := mem_filter.mpr ⟨hv,edge⟩
    exact no (mem_filter.mpr ⟨h,(own V h).1⟩)
  have eq : pairSum x U (L.C i) - ∑ e ∈ L.finalLabels i U, x e =
      ∑ V ∈ s.C, R.above U V := by
    rw [final_member_labels L i hu,hc]
    change pairSum x U (s.C.biUnion id) - _ = _
    rw [← R.union_mass U sub,← sum_sub_distrib]
    refine sum_congr rfl fun V hv => ?_
    have ne : U ≠ V := (end_separate hu (ha.C_sub hv)).1
    rw [Bands.Region.above,Bands.Region.mass,ite_eq_right ne]
  have h : ∑ V ∈ s.C, R.above U V ≤ R.up U :=
    sum_le_sum_of_subset_of_nonneg sub
      fun V hv _ => R.above_nn hx (ha.sub (Bands.Region.Step.ends_sub ha hu)) hv
  rw [eq]
  refine h.trans ?_
  have hl := (L.localPlan _).high_le hx (L.in_plan i)
    (show s.U ∈ s.ends from mem_insert_self ..)
  have hr := (L.localPlan _).high_le hx (L.in_plan i)
    (show s.V ∈ s.ends from mem_insert_of_mem (mem_singleton_self _))
  change R.up U ≤ R.up s.U + R.up s.V - R.above s.U s.V
  change R.above s.U s.V ≤ R.up s.U at hl
  change R.above s.U s.V ≤ R.up s.V at hr
  change U ∈ insert s.U {s.V} at hu
  rcases mem_insert.mp hu with e|e
  · rw [e]; linarith only [hr]
  rw [mem_singleton.mp e]; linarith only [hl]

theorem left_cost (own : AllIn L i t (L.U i) A) :
    L.memberDeficit i ≤ Bands.Region.Schedule.high (L.site i) (L.step i) := by
  have p := all_paid (mem_insert_self ..) own
  have h := sum_sdiff (f:=x) (L.finalLabels_sub i)
  rw [sum_betweenEdges x (L.principal_disjoint_U i)] at h
  change L.memberDeficit i + (∑ e ∈ L.finalLabels i (L.U i), x e) =
    pairSum x (L.U i) (L.C i) at h
  rw [eq_sub_of_add_eq h]
  exact p

theorem right_cost (own : AllIn L i t (L.V i) B) :
    partnerDeficit L i ≤ Bands.Region.Schedule.high (L.site i) (L.step i) := by
  have p := all_paid (mem_insert_of_mem (mem_singleton_self _)) own
  have h := L.principal_massW i
  rw [sum_betweenEdges x (L.principal_disjoint_V i)] at h
  rw [partnerDeficit,← h]
  exact p

theorem top_costs (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : part L (Route.top L i) X.A = part L (Route.top L i) Y.A) :
    L.memberDeficit i ≤ Bands.Region.Schedule.high (L.site i) (L.step i) ∧
    partnerDeficit L i ≤ Bands.Region.Schedule.high (L.site i) (L.step i) := by
  obtain ⟨a,b⟩ := coincidence X Y hi full (Route.top_band L i) eq
  exact ⟨left_cost a,right_cost b⟩

theorem ready_cost (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    {h : ℝ} (p : Route.Ready L i h A) :
    L.memberDeficit i ≤ Bands.Region.Schedule.high (L.site i) (L.step i) := by
  obtain ⟨X,Y,ex,ey,_⟩ := p.pieces
  exact (top_costs hi full X Y (ex.trans ey.symm)).1

end Bypass
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.top_costs
