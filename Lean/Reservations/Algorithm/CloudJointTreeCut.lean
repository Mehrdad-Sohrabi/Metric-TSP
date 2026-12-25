import CloudJointTree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing a per-band strip from two measured thresholds -/
namespace Reservations.Paper.Cable.OldRows
set_option maxHeartbeats 1150000
set_option maxRecDepth 10300
noncomputable section
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Batch.Network
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {s : KitData} {a : Sample}

theorem TreeAt.strip_spec (ok : TreeAt W code S s) (hT : Bands.Greedy L.priorityKey T)
    (row : At W code i a) (h : ℚ) :
    ForestAt L T (h:ℝ) code (L.site i).level (strip h s a) := by
  refine ⟨row.level,?_,?_,?_⟩
  · simp [strip,Market.vertices,ok.count]
  · have top := ok.forest_spec hT a.1.2.1
    rw [row.price] at top
    exact top
  have eq : (low h a.1.2.1:ℝ) = Bands.Schedules.ceiling d (L.site i).level (h:ℝ) := by
    unfold low
    have ne : (Column.mu:ℝ) ≠ 0 := by
      intro zero
      have pos := d.positive ((L.site i).level+1)
      rw [d.upper,zero,zero_mul] at pos
      exact lt_irrefl _ pos
    rw [Rat.cast_mul,row.price,topPrice,d.upper,Bands.Schedules.ceiling,Spokes.Windows.floorPrice,
      Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_add,Rat.cast_one,
      ←mul_assoc,div_mul_cancel₀ _ ne]
    ring
  have base := ok.forest_spec hT (low h a.1.2.1)
  rw [eq] at base
  exact base
end

end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.TreeAt.strip_spec
