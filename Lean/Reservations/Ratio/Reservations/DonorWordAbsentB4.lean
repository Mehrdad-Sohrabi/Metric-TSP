import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary120 : Borders false [g120, g121] sides := by
  apply verify
  decide +kernel
theorem boundary122 : Borders false [g122, g123] sides := by
  apply verify
  decide +kernel
theorem boundary124 : Borders false [g124, g125] sides := by
  apply verify
  decide +kernel
theorem boundary126 : Borders false [g126, g127] sides := by
  apply verify
  decide +kernel
theorem boundary128 : Borders false [g128, g129] sides := by
  apply verify
  decide +kernel
theorem border120 : Borders false block120 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary120 boundary122) boundary124) boundary126) boundary128)
theorem boundary130 : Borders false [g130, g131] sides := by
  apply verify
  decide +kernel
theorem boundary132 : Borders false [g132, g133] sides := by
  apply verify
  decide +kernel
theorem boundary134 : Borders false [g134, g135] sides := by
  apply verify
  decide +kernel
theorem boundary136 : Borders false [g136, g137] sides := by
  apply verify
  decide +kernel
theorem boundary138 : Borders false [g138, g139] sides := by
  apply verify
  decide +kernel
theorem border130 : Borders false block130 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary130 boundary132) boundary134) boundary136) boundary138)
theorem boundary140 : Borders false [g140, g141] sides := by
  apply verify
  decide +kernel
theorem boundary142 : Borders false [g142, g143] sides := by
  apply verify
  decide +kernel
theorem boundary144 : Borders false [g144, g145] sides := by
  apply verify
  decide +kernel
theorem boundary146 : Borders false [g146, g147] sides := by
  apply verify
  decide +kernel
theorem boundary148 : Borders false [g148, g149] sides := by
  apply verify
  decide +kernel
theorem border140 : Borders false block140 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary140 boundary142) boundary144) boundary146) boundary148)
end Reservations.DonorTickets.Absent
