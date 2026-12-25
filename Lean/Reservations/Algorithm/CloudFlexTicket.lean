import CloudFlexHigh
import CloudFlexCheap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Enumerating the potentially admissible ordered directions

All endpoints are recovered from the deletion itself. The scans of
the final children may return duplicates, but every valid outgoing
direction occurs in the candidate list.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 1850000
set_option maxRecDepth 8500

def channels (g : Evaluation) : Sides :=
  ([g.2.1.1.1,g.2.1.1.2].product g.2.2.2).filter (adjacent g.1)

/-- Mode 0 is the ordinary request, 1 the witness, 2 the far request,
3 the supplemental low request, and 4 the dormant cheap request. -/
abbrev Ticket := (Evaluation × Cells) × ℚ × ℕ × Cell

def admitted (p : Ticket) (a : Arc) :=
  let g := p.1.1
  let u := p.2.2.2
  let i := p.2.2.1
  let inside := listedIn g.1.1.1 g.2.1.2.2 a.2
  let begins := equalCity g.1.1.1 a.1 u
  if i == 0 then begins && allowed g p.1.2 a
  else if i == 1 then !inside
  else if i == 2 then equalCity g.1.1.1 a.1 (lesser g) && inside
  else if i == 3 then begins
  else equalCity g.1.1.1 a.1 g.2.1.1.1 && cheapArc g.1 a

def alternatives (p : Ticket) := (p.2.1,(channels p.1.1).filter (admitted p))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {a : Arc}

def Outgoing (L : d.Schedules hx) (i : Fin L.m) (E : Adjacency d) :=
  E.parent = L.site i ∧ E.U ∈ (L.step i).ends ∧
    E.V ∈ (L.localPlan (L.site i)).final

def DescribesPair (E : Adjacency d) (a : Arc) :=
  members n a.1 = E.U ∧ members n a.2 = E.V

theorem Snapshot.of_channel (h : Snapshot L i g) (ha : a ∈ channels g) :
    ∃ E, Outgoing L i E ∧ DescribesPair E a := by
  obtain ⟨hm,he⟩ := List.mem_filter.mp ha
  obtain ⟨hu,hv⟩ := List.mem_product.mp hm
  have hs : members n a.1 ∈ (L.step i).ends := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with eq|eq
    · rw [eq,h.atStep.first]
      exact mem_insert_self ..
    rw [eq,h.atStep.second]
    exact mem_insert_of_mem (mem_singleton_self _)
  have ht : members n a.2 ∈ (L.localPlan (L.site i)).final := by
    rw [← h.final,List.mem_toFinset]
    exact List.mem_map.mpr ⟨_,hv,rfl⟩
  exact ⟨⟨_,_,_,L.removal_parent _ hs,(L.localPlan _).final_sub ht,(h.arc_adj _).mp he⟩,
    ⟨rfl,hs,ht⟩,rfl,rfl⟩

theorem Snapshot.channel_of (h : Snapshot L i g) {E : Adjacency d}
    (he : Outgoing L i E) : ∃ a ∈ channels g, DescribesPair E a := by
  obtain ⟨hp,hu,hv⟩ := he
  have src : ∃ U ∈ [g.2.1.1.1,g.2.1.1.2], members n U = E.U := by
    rcases mem_insert.mp hu with h₁|h₂
    · exact ⟨_,List.mem_cons_self ..,h.atStep.first.trans h₁.symm⟩
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_self ..),
      h.atStep.second.trans (mem_singleton.mp h₂).symm⟩
  obtain ⟨U,hu,hs⟩ := src
  rw [← h.final,List.mem_toFinset,List.mem_map] at hv
  obtain ⟨V,hv,ht⟩ := hv
  refine ⟨(U,V),List.mem_filter.mpr
    ⟨List.mem_product.mpr ⟨hu,hv⟩,(h.arc_adj _).mpr ?_⟩,hs,ht⟩
  simpa only [hs,ht,← hp] using E.adjacent

theorem Snapshot.inside_iff (h : Snapshot L i g) (V : Cell) :
    listedIn g.1.1.1 g.2.1.2.2 V = true ↔ members n V ∈ (L.step i).C := by
  rw [h.size,listedIn_iff,← h.atStep.component,List.mem_toFinset,List.mem_map]

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.channel_of
#print axioms Reservations.Paper.Flex.Measure.Snapshot.of_channel
