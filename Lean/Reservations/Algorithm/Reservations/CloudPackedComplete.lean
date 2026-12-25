import Reservations.UltraJobs.BatchE00Scalar
import Reservations.UltraJobs.E03V296
import Reservations.UltraJobs.E04V296

/-!
The three historical blocks have 541 checks in total. The restricted
grid has 508 active rows in these blocks, and already has a separate
checked sample at E03, mean 92. Keep all 33 additional checks.
-/
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private def blockSize (rows : ℕ → List Count.Row) (lo len : ℕ) : ℕ :=
  (List.range len).foldl (fun t s => t + (rows (lo+s)).length) 0

private def activeRows (s : ℕ) := (Count.rows s).filter Count.active

theorem retained_count :
    blockSize (retainedRows false) 0 112 = 472 ∧
    blockSize (retainedRows true) 296 5 = 42 ∧
    blockSize (retainedRows false) 296 5 = 27 ∧
    blockSize activeRows 0 112 + 2 * blockSize activeRows 296 5 = 508 ∧
    (activeRows 92).length = 4 := by
  decide +kernel

theorem retained_complete :
    (Tables data00 dataPacked00 ∧ RetainedSegment data00 dataPacked00 false 0 112) ∧
    (Tables data03 dataPacked03 ∧ RetainedSegment data03 dataPacked03 true 296 5) ∧
    (Tables data04 dataPacked04 ∧ RetainedSegment data04 dataPacked04 false 296 5) :=
  ⟨⟨tables00, coveredE00Prefix⟩, ⟨tables03, coveredE03V296⟩,
    ⟨tables04, coveredE04V296⟩⟩

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.retained_count
#print axioms Reservations.Exterior.CertKernel.Ultra.retained_complete
