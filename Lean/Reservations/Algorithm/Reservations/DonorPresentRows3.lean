import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem vertices180 : Passed ports ((raw.drop 180).take 10) := by
  constructor <;> decide +kernel
end Reservations.DonorTickets.Present
