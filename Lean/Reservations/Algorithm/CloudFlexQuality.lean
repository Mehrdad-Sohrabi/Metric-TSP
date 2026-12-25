import CloudKeepMargins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Removing the arbitrary block decomposition from the contributor test

For a safe vertex, stability already connects its component after
removal. A covering block therefore absorbs all final neighbors.
It is a genuine biconnected block exactly when there are two distinct
neighbors, and the test can use the safe anchor as one of them.
-/
noncomputable section
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual Bands.Region.Schedule
open scoped Classical
set_option maxHeartbeats 1450000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {v a : Piece n}

theorem safe_connected (h : q.Safe v a) :
    connectedOn R.graph ((cluster R.graph q.final v).erase v) := by
  let K := (cluster R.graph q.final v).erase v
  have ha : a ∈ K := adjacent_mem h.final h.anchor h.edge
  have toAnchor (B : Piece n) (hb : B ∈ K) :
      (remaining R.graph K).Reachable a B := by
    obtain ⟨hn,hb'⟩ := mem_erase.mp hb
    obtain ⟨hf,hr⟩ := mem_cluster.mp hb'
    obtain ⟨u,hu,he,ht⟩ := neighbor_of_reachable R.graph q.final
      (mem_erase.mpr ⟨hn,hf⟩) hr.symm
    have r := (h.stable u (mem_erase.mp hu).2 he).trans ht.symm
    refine (propagate_reachable r
      (fun w => w ∈ K ∧ (remaining R.graph K).Reachable a w)
      ⟨ha,SimpleGraph.Reachable.refl _⟩ ?_).2
    intro y z hy edge
    have hz : z ∈ K := by
      obtain ⟨hne,hf⟩ := mem_erase.mp edge.2.2
      have his := mem_cluster.mp (mem_erase.mp hy.1).2
      have yz : (remaining R.graph q.final).Adj y z := ⟨edge.1,his.1,hf⟩
      exact mem_erase.mpr ⟨hne,mem_cluster.mpr ⟨hf,his.2.trans yz.reachable⟩⟩
    have yz : (remaining R.graph K).Adj y z := ⟨edge.1,hy.1,hz⟩
    exact ⟨hz,hy.2.trans yz.reachable⟩
  exact fun u hu w hw => (toAnchor _ hu).symm.trans (toAnchor _ hw)

theorem contributes_simple :
    v ∈ q.contributes ↔ v ∈ q.final ∧ cutSum x v - 2 ≤ (Column.y:ℝ) ∧ q.loss v < 1 ∧
      ∃ a, q.Safe v a ∧ ∃ b ∈ q.final, b ≠ a ∧ R.graph.Adj v b := by
  constructor
  · intro hv
    obtain ⟨hf,⟨J,hJ,hc,hv⟩,_,⟨a,ha⟩,he,hl⟩ := mem_filter.mp hv
    obtain ⟨u,hu,w,hw,hne⟩ := one_lt_card.mp (hc.two hv)
    refine ⟨hf,he,hl,a,ha,?_⟩
    by_cases eq : w = a
    · obtain ⟨hu,hadj,_⟩ := mem_usable.mp hu
      exact ⟨u,q.blocks.sub J hJ hu,eq ▸ hne,hadj⟩
    obtain ⟨hw,hadj,_⟩ := mem_usable.mp hw
    exact ⟨w,q.blocks.sub J hJ hw,eq,hadj⟩
  rintro ⟨hf,he,hl,a,ha,b,hb,hne,hvb⟩
  have conn := safe_connected ha
  obtain ⟨J,hJ,hv,hA⟩ := q.blocks.cover v hf a ha.anchor ha.edge
  have hB := q.blocks.absorb J hJ v hv conn b hb hvb
  refine mem_filter.mpr ⟨hf,⟨J,hJ,?_,hv⟩,conn,⟨a,ha⟩,he,hl⟩
  refine (q.blocks.cases J hJ).resolve_left ?_
  intro he
  have pair : 1 < (J.erase v).card := one_lt_card.mpr
    ⟨b,mem_erase.mpr ⟨hvb.ne.symm,hB⟩,a,mem_erase.mpr ⟨ha.edge.ne.symm,hA⟩,hne⟩
  have hs := card_erase_add_one hv
  omega

end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.contributes_simple
