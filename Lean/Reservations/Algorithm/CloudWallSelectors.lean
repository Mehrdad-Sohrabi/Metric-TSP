import CloudWallContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Site filters for the marker, bridge and spine portfolios -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows SmallCut Manuscript.Sparse Manuscript.Sparse.Shore
set_option maxHeartbeats 2100000
set_option maxRecDepth 10900

def marker (p : Portfolio) (s : Sample) := loose p s && adjacent p s

def regular (p : Portfolio) (s : Sample) :=
  loose p s && (!(adjacent p s) && !(thirdCell p s))

def bridge (p : Portfolio) (s : Sample) := regular p s && !(keptAll p s)
def spine (p : Portfolio) (s : Sample) := regular p s && keptAll p s

def markerIds (a : OldRows.Program) := pickIds (prepare a) marker
def regularIds (a : OldRows.Program) := pickIds (prepare a) regular
def bridgeIds (a : OldRows.Program) := pickIds (prepare a) bridge
def spineIds (a : OldRows.Program) := pickIds (prepare a) spine

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i : Fin L.m}
  {s : Sample} {p : Portfolio}
namespace Ready
variable (h : Ready W code p) (f : At W code i s)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
include h f

theorem loose_row : loose p s = true ↔ 0 < capDue W i ∧ ¬Focused L i := by
  rw [loose,Bool.and_eq_true,h.active_iff f,Bool.not_eq_true',← Bool.not_eq_true,
    (h.row f).focused_iff]

include hc hT full

theorem marker_iff : marker p s = true ↔ i ∈ nearSites L (capDue W) := by
  have P := prices_capDue hc hT W
  rw [marker,Bool.and_eq_true,h.loose_row f]
  by_cases test : 0 < capDue W i ∧ ¬Focused L i
  · obtain ⟨pos,off⟩ := test
    have far := (P.pending i pos).2.2.1
    let X : L.Anchor i (L.U i) (anchorMass L i) := chooseAnchor far (full _) (mem_insert_self ..)
    let Y : L.Anchor i (L.V i) (anchorMass L i) :=
      chooseAnchor far (full _) (mem_insert_of_mem (mem_singleton_self _))
    rw [and_iff_right (show 0 < capDue W i ∧ ¬Focused L i from ⟨pos,off⟩),
      h.adjacent_iff f far (full _) X Y,Shore.near_iff hc hT full P X Y pos off]
  exact iff_of_false (fun h => test h.1) (fun h => test (mem_filter.mp (mem_filter.mp h).1).2)

theorem regular_iff : regular p s = true ↔ i ∈ regularSites L (capDue W) := by
  have P := prices_capDue hc hT W
  rw [regular,Bool.and_eq_true,h.loose_row f]
  by_cases test : 0 < capDue W i ∧ ¬Focused L i
  · rw [and_iff_right test]
    have far := (P.pending i test.1).2.2.1
    let X : L.Anchor i (L.U i) (anchorMass L i) := chooseAnchor far (full _) (mem_insert_self ..)
    let Y : L.Anchor i (L.V i) (anchorMass L i) :=
      chooseAnchor far (full _) (mem_insert_of_mem (mem_singleton_self _))
    rw [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,h.adjacent_iff f far (full _) X Y,h.thirdCell_iff f far (full _),
      Shore.regular_iff hc hT full P X Y test.1 test.2]
  refine iff_of_false (fun h => test h.1) ?_
  intro hr
  simp only [regularSites,distant,fragmented,mem_filter] at hr
  exact test hr.1.1.1.2
end Ready

variable {a : OldRows.Program} (ok : Good W a) (own : FirstOwner L)
    (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
include ok own hc hT full

theorem markerIds_spec (i : Fin L.m) :
    i.val ∈ markerIds a ↔ i ∈ nearSites L (capDue W) := by
  have h := prepare_spec ok own
  exact h.ids marker (fun j => j ∈ nearSites L (capDue W)) fun _ _ f => h.marker_iff f hc hT full

theorem regularIds_spec (i : Fin L.m) :
    i.val ∈ regularIds a ↔ i ∈ regularSites L (capDue W) := by
  have h := prepare_spec ok own
  exact h.ids regular (fun j => j ∈ regularSites L (capDue W)) fun _ _ f => h.regular_iff f hc hT full

theorem bridgeIds_spec (i : Fin L.m) :
    i.val ∈ bridgeIds a ↔ i ∈ (regularSites L (capDue W)).filter (fun j => ¬Triangle.Stayed L j) := by
  have h := prepare_spec ok own
  refine h.ids bridge
    (fun j => j ∈ (regularSites L (capDue W)).filter (fun j => ¬Triangle.Stayed L j)) ?_
  intro j b f
  rw [bridge,Bool.and_eq_true,h.regular_iff f hc hT full,Bool.not_eq_true',
    ← Bool.not_eq_true,h.keptAll_iff f,mem_filter]

theorem spineIds_spec (i : Fin L.m) :
    i.val ∈ spineIds a ↔ i ∈ (regularSites L (capDue W)).filter (Triangle.Stayed L) := by
  have h := prepare_spec ok own
  refine h.ids spine
    (fun j => j ∈ (regularSites L (capDue W)).filter (Triangle.Stayed L)) ?_
  intro j b f
  rw [spine,Bool.and_eq_true,h.regular_iff f hc hT full,h.keptAll_iff f,mem_filter]
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.markerIds_spec
#print axioms Reservations.Paper.Due.bridgeIds_spec
#print axioms Reservations.Paper.Due.spineIds_spec
