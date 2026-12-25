import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem vertices60 : Passed ports ((raw.drop 60).take 10) := by
  constructor <;> decide +kernel
theorem vertices70 : Passed ports ((raw.drop 70).take 10) := by
  constructor <;> decide +kernel
theorem vertices80 : Passed ports ((raw.drop 80).take 10) := by
  constructor <;> decide +kernel
theorem vertices90 : Passed ports ((raw.drop 90).take 10) := by
  constructor <;> decide +kernel
theorem vertices100 : Passed ports ((raw.drop 100).take 10) := by
  constructor <;> decide +kernel
theorem vertices110 : Passed ports ((raw.drop 110).take 10) := by
  constructor <;> decide +kernel
end Reservations.DonorTickets.Present
