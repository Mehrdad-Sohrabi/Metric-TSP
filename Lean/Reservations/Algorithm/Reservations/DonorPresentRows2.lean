import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem vertices120 : Passed ports ((raw.drop 120).take 10) := by
  constructor <;> decide +kernel
theorem vertices130 : Passed ports ((raw.drop 130).take 10) := by
  constructor <;> decide +kernel
theorem vertices140 : Passed ports ((raw.drop 140).take 10) := by
  constructor <;> decide +kernel
theorem vertices150 : Passed ports ((raw.drop 150).take 10) := by
  constructor <;> decide +kernel
theorem vertices160 : Passed ports ((raw.drop 160).take 10) := by
  constructor <;> decide +kernel
theorem vertices170 : Passed ports ((raw.drop 170).take 10) := by
  constructor <;> decide +kernel
end Reservations.DonorTickets.Present
