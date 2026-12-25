import CloudJointInstructions
import Reservations.CloudBlockPackets
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Price every reservation occurrence. Equal tests need not be
merged, and parallel purchased edges keep their full multiplicity. -/
noncomputable section
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Paper.Cable
open Reservations.Route

set_option maxHeartbeats 2200000
set_option maxRecDepth 9200
variable {n k : ℕ} {K : Kit n} {c x : Vec n} {es : Rows} {rows : List Source}

structure Recorded (K : Kit n) (es : Rows) (rows : List Source) where
  edges : Copies K.1 es
  rule : Fin rows.length → Rule n
  counts : univ.val.map rule = K.2
  tests : Instructions univ (Rule.backup ∘ rule) (Rule.shore ∘ rule) (Rule.menu ∘ rule) rows

namespace Recorded
variable (R : Recorded K es rows)

theorem stored (i : Fin rows.length) : R.rule i ∈ K.2 := by
  rw [← R.counts]
  exact Multiset.mem_map.mpr ⟨i,mem_val.mpr (mem_univ _),rfl⟩

theorem odd (h : OddAfter 0 K) (i : Fin rows.length) :
    Odd (crossings (R.rule i).shore K.1) := by
  simpa only [zero_add] using h (R.rule i) (R.stored i)

theorem connected (hn : 1 ≤ n) (hu : Unifies K) (J : Labels n) :
    (support (K.1 + J.val + copies (Reservations.missed univ (Rule.menu ∘ R.rule) J)
      (Rule.backup ∘ R.rule))).Connected := by
  refine (restored hn hu J).mono (SimpleGraph.fromEdgeSet_mono ?_)
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · exact Multiset.mem_add.mpr (.inl h)
  obtain ⟨r,hr,eq⟩ := mem_copies.mp h
  obtain ⟨hm,hd⟩ := mem_filter.mp hr
  have mem := Multiset.mem_toFinset.mp hm
  rw [← R.counts] at mem
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp mem
  exact Multiset.mem_add.mpr (.inr
    (mem_copies.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hd⟩,eq⟩))

theorem price :
    cost c (K.1 + copies univ (Rule.backup ∘ R.rule)) + lpCost c x / 2 -
      (∑ i, (c (R.rule i).backup - c (R.rule i).backup *
        ∑ e ∈ cutEdges (R.rule i).shore \ (R.rule i).menu, x e)) =
        Charge c c x K + lpCost c x / 2 := by
  rw [cost_add,cost_copies,sum_sub_distrib,charge_eq,← R.counts,Multiset.map_map]
  change cost c K.1 + (∑ i, c (R.rule i).backup) + lpCost c x / 2 -
    ((∑ i, c (R.rule i).backup) - ∑ i, Rule.fee c x (R.rule i)) =
    cost c K.1 + (∑ i, Rule.fee c x (R.rule i)) + lpCost c x / 2
  ring

end Recorded
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.Recorded.connected
#print axioms Reservations.Paper.Basis.Recorded.price
