import CloudKeepLabels
import PaperWall
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Wall decisions depend on split sides, independently of their indices -/
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

theorem outcomes_renumber (n : ℕ) (f : ℕ → ℕ) (Y : Flex.Data) (p : Probe)
    (D : Node) (V Q : Nodes) (a : Bool × ℚ × ℚ) :
    outcomes ((((p,D),V,Q)),Flex.tables n p.2 D (Flex.renumberAll f Y),a) =
      outcomes ((((p,D),V,Q)),Flex.tables n p.2 D Y,a) := by
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [outcomes,passed,Flex.tables,Flex.renumberAll,Bool.not_eq_true',
      ← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff,List.forall_mem_map]
    rfl
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simp only [outcomes,middle,second,replies,options,Flex.tables,Flex.renumberAll,
      Bool.not_eq_true',← Bool.not_eq_true,existsHit_iff,List.isEmpty_iff,
      List.mem_map]
    simp only [exists_exists_and_eq_and,List.filter_eq_nil_iff,List.forall_mem_map]
    rfl
  rfl

end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.outcomes_renumber
