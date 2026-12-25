import CloudJointRefundRank
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordered completion as a graph query -/
noncomputable section
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
open PriorityRefund OldRows

open scoped Classical
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} (W : Realized L T)
  {h : ℝ} (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (j : ℤ)

def contacts (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204) (j : ℤ) :=
  ((A j).data hh).forest.image (A j).label

def earlierSet (j : ℤ) (e : Label n) :=
  (PriorityRefund.available L h T (discard J A h) j).filter fun f => orderKey W f < orderKey W e

def before (j : ℤ) (e : Label n) :=
  L.lowPrefix (ceiling d j h) ∪ contacts A hh j ∪ earlierSet W J A (h:=h) j e

include hT in
theorem valid_before (e : Label n) : before W J A hh j e ⊆ TSPGap.edgeFinset n := by
  refine union_subset (union_subset ?_ ?_) ?_
  · exact (filter_subset _ _).trans (filter_subset _ _)
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact cutEdges_subset_edgeFinset'' _
      ((A j).cuts (mem_filter.mp (((A j).data hh).kruskal.sub hp)).1)
  intro e he
  exact subset_edgeFinset_of_isSpanningTree hT.tree
    (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1

theorem decision (u v : Fin n) :
    s(u,v) ∈ PriorityRefund.keep J A hh hT W j ↔
      s(u,v) ∈ PriorityRefund.available L h T (discard J A h) j ∧
      ¬(edgeGraph (before W J A hh j s(u,v))).Reachable u v := by
  rw [PriorityRefund.keep,(PriorityRefund.complete A hh hT W (discard J A h) j).decision]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨P,low,fixed,prev,miss⟩ path
    have stable : Quotient.Stable P (before W J A hh j s(u,v)) := by
      intro a b he
      rcases mem_union.mp he with base|old
      · rcases mem_union.mp base with init|contact
        · exact low _ _ init
        obtain ⟨p,hp,eq⟩ := mem_image.mp contact
        change s(((A j).point p).1,((A j).point p).2) = s(a,b) at eq
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact fixed _ hp
        exact (fixed _ hp).symm
      exact prev _ _ (mem_filter.mp old).1 (mem_filter.mp old).2
    exact miss (stable.path path)
  intro no
  let G := edgeGraph (before W J A hh j s(u,v))
  have stable : Quotient.Stable (G.Reachable u) (before W J A hh j s(u,v)) := by
    intro a b he
    by_cases same : a = b
    · rw [same]
    have path : G.Reachable a b := (edgeGraph_adj.mpr ⟨he,same⟩).reachable
    exact ⟨fun h => h.trans path,fun h => h.trans path.symm⟩
  refine ⟨G.Reachable u,fun _ _ he => stable _ _ (mem_union_left _ (mem_union_left _ he)),
    fun p hp => stable _ _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hp))),
    fun a b he lt => stable _ _ (mem_union_right _ (mem_filter.mpr ⟨he,lt⟩)),
    fun eq => no (eq.mp (SimpleGraph.Reachable.refl _))⟩

end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.decision
