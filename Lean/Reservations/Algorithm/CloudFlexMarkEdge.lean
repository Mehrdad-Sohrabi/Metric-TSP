import CloudFlexStatic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The unique terminal edge and the weighted set of fresh sites -/
noncomputable section
namespace Reservations.Paper.Cable.Fresh
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff Marker Marker.Lifted
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Flex Route
set_option maxHeartbeats 1550000
set_option maxRecDepth 10000

variable {n : ℕ} {E D : Labels (n+1)} {u v : Fin (n+1)} {e : Label (n+1)}

theorem exit_mem (p : Minimal E D u v) (he : e ∈ D) :
    e ∈ cutEdges (component E v) ↔ component (E ∪ D.erase e) v = component E v := by
  constructor
  · intro cut
    obtain ⟨f,hf,eq⟩ := p.terminal_edge
    by_cases h : e = f
    · exact h.symm ▸ eq
    rw [← eq] at cut
    have mem : e ∈ E ∪ D.erase f := mem_union_right _ (mem_erase.mpr ⟨h,he⟩)
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp cut
    exact False.elim ((mem_compl.mp hb) (mem_component.mpr ((mem_component.mp ha).trans
      (reach_of_mem (N:=(E ∪ D.erase f).val) mem rfl))))
  intro eq
  rw [← eq]
  have path : (support (insert e (E ∪ D.erase e)).val).Reachable u v := by
    rw [← union_insert,insert_erase he]
    exact p.path
  have no := p.necessary _ he
  obtain ⟨a,ha,b,hb,eq'⟩ := inserted path no
  subst e
  exact mem_cutEdges_pair.mpr (.inr ⟨hb,fun h =>
    no ((mem_component.mp ha).trans (mem_component.mp h).symm)⟩)

theorem exits (p : Minimal E D u v) : ∃ e ∈ D, e ∈ cutEdges (component E v) := by
  obtain ⟨e,he,eq⟩ := p.terminal_edge
  exact ⟨e,he,(exit_mem p he).mpr eq⟩

variable {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {path : Fin L.m → Labels (n+1)} {S : Finset (Fin L.m)} {h : ℝ}
  (R : Lifted.Portfolio W S h path)

def freshSites (S : Finset (Fin L.m)) (path : Fin L.m → Labels (n+1)) :=
  S.filter (Adds path S)

include R in
theorem weight (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    (∑ i ∈ S, L.price i) ≤ ∑ i ∈ freshSites S path, (Marker.units path S i:ℝ) * L.price i := by
  obtain ⟨A,sub,adds,le⟩ := refined_weighted (R.colors hT full) L.price
    (fun _ _ => Assembly.sitePrice_nonneg L _) (fun _ hi _ hj _ => R.overlap hi hj)
  refine le.trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · exact fun i hi => mem_filter.mpr ⟨sub hi,adds _ hi⟩
  exact fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (Assembly.sitePrice_nonneg L i)

def endCell (i : Fin L.m) (hi : i ∈ S) :=
  component (Route.lifted W i h) (R.obs i hi).q

theorem picked (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (off : R.Outside) (f : Fin L.m → Label (n+1))
    (found : ∀ i, ∀ hi : i ∈ S, Adds path S i →
      f i ∈ path i ∧ (∀ j ∈ S, j < i → f i ∉ path j) ∧
      (Exclusive path S i → f i ∈ cutEdges (endCell R i hi))) :
    Lifted.Picked R (freshSites S path) f ∧
      ∀ i ∈ freshSites S path, Exclusive path S i →
        Route.Fits L i (Route.lifted W i h) (path i) (f i) := by
  have get (i) (hi : i ∈ freshSites S path) :=
    found i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  refine ⟨⟨filter_subset _ _,fun i hi => (get i hi).1,fun i hi => (get i hi).2.1⟩,?_⟩
  intro i hi solo
  have hs := (mem_filter.mp hi).1
  have m := R.min i hs
  exact (R.obs i hs).left_fit hT full (R.sub i hs) m (get i hi).1
    ((exit_mem m (get i hi).1).mp ((get i hi).2.2 solo)) (off i hs)

end Reservations.Paper.Cable.Fresh
#print axioms Reservations.Paper.Cable.Fresh.picked
#print axioms Reservations.Paper.Cable.Fresh.weight

