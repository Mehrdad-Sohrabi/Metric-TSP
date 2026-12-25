import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary210 : Borders false [g210, g211] sides := by
  apply verify
  decide +kernel
theorem boundary212 : Borders false [g212] sides := by
  apply verify
  decide +kernel
theorem border210 : Borders false block210 sides :=
  (Score.join false boundary210 boundary212)
end Reservations.DonorTickets.Absent
