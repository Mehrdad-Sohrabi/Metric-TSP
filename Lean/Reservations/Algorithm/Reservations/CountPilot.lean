import Reservations.CountSegments

/-! A full interior-mean sample, covering all admissible shifts and trial counts. -/
namespace Reservations.Exterior.CertKernel.Count
set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem pilot92 : run data03 92 = true := by decide +kernel

end Reservations.Exterior.CertKernel.Count
#print axioms Reservations.Exterior.CertKernel.Count.pilot92
