import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem profile30 : h30.valid = true := by decide +kernel
theorem profile31 : h31.valid = true := by decide +kernel
theorem profile32 : h32.valid = true := by decide +kernel
theorem profile33 : h33.valid = true := by decide +kernel
end Reservations.DonorTickets.Present
