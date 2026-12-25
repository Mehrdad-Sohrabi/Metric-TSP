import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem profile45 : h45.valid = true := by decide +kernel
theorem profile46 : h46.valid = true := by decide +kernel
theorem profile47 : h47.valid = true := by decide +kernel
end Reservations.DonorTickets.Absent
