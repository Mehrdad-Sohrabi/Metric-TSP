import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem vertices0 : Passed ports ((raw.drop 0).take 10) := by
  constructor <;> decide +kernel
theorem vertices10 : Passed ports ((raw.drop 10).take 10) := by
  constructor <;> decide +kernel
theorem vertices20 : Passed ports ((raw.drop 20).take 10) := by
  constructor <;> decide +kernel
theorem vertices30 : Passed ports ((raw.drop 30).take 10) := by
  constructor <;> decide +kernel
theorem vertices40 : Passed ports ((raw.drop 40).take 10) := by
  constructor <;> decide +kernel
theorem vertices50 : Passed ports ((raw.drop 50).take 10) := by
  constructor <;> decide +kernel
end Reservations.DonorTickets.Present
