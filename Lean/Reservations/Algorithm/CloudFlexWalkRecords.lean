import CloudFlexWalkContrib
import CloudKeepHistory
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recovering all earlier deletions at the same parent

The first endpoint identifies its parent uniquely. Filtering by
membership in the child list recovers all the corresponding locations
without using a region identifier or a chosen enumeration.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1700000
set_option maxRecDepth 9200

def records (n : ℕ) (K : Cells) (P : List Location) :=
  P.filter fun p => listedIn n K p.1.1

def locations (G : List Evaluation) := G.map fun g => g.2.1

def activeAt (P : List Location) (g : Evaluation) :=
  contributors ((g.1,g.2.2.2),records g.1.1.1 g.2.2.1 P)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {R : d.Region}
    {G : List Evaluation} {K : Cells}

theorem site_of_step (L : d.Schedules hx) {s : Region.Step (n+1)}
    (hs : s ∈ (L.localPlan R).steps) : ∃ i, L.site i = R ∧ L.step i = s := by
  obtain ⟨j,hj⟩ := L.enum.surjective ⟨R,⟨s,hs⟩⟩
  exact ⟨j,congrArg Sigma.fst hj,congrArg (fun k => k.2.val) hj⟩

theorem Summaries.records (h : Summaries L G)
    (hk : reads (n+1) K = R.children) :
    StepsFor (L.localPlan R) (Measure.records (n+1) K (locations G)) := by
  have test {j : Fin L.m} {g : Evaluation} (hg : Snapshot L j g) :
      listedIn (n+1) K g.2.1.1.1 = true ↔ L.site j = R := by
    rw [listedIn_iff,← reads_iff,hk,hg.atStep.first]
    exact ⟨fun he => child_unique (L.U_mem j) he,fun he => he ▸ L.U_mem j⟩
  constructor
  · intro p hp
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,hj⟩ := h.sound v hv
    have eq := (test hj).mp hp
    exact ⟨L.step j,by rw [← eq]; exact L.in_plan j,hj.atStep⟩
  · intro t ht
    obtain ⟨j,eq,rfl⟩ := site_of_step L ht
    obtain ⟨v,hv,hj⟩ := h.complete j
    exact ⟨v.2.1,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨v,hv,rfl⟩,(test hj).mpr eq⟩,
      hj.atStep⟩

theorem Snapshot.activeAt (h : Snapshot L i g) (hs : Summaries L G) :
    reads (n+1) (Measure.activeAt (locations G) g) =
      (L.localPlan (L.site i)).contributes := by
  have eq : g.1 = (((n+1),g.1.1.2),g.1.2) :=
    congrArg (fun m => ((m,g.1.1.2),g.1.2)) h.size
  rw [Measure.activeAt,h.size,eq]
  exact h.ctx.contributors_eq h.final (hs.records h.children)

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.activeAt
