import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary120 : Borders true [g120, g121] sides := by
  apply verify
  decide +kernel
theorem boundary122 : Borders true [g122, g123] sides := by
  apply verify
  decide +kernel
theorem boundary124 : Borders true [g124, g125] sides := by
  apply verify
  decide +kernel
theorem boundary126 : Borders true [g126, g127] sides := by
  apply verify
  decide +kernel
theorem boundary128 : Borders true [g128, g129] sides := by
  apply verify
  decide +kernel
theorem border120 : Borders true block120 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary120 boundary122) boundary124) boundary126) boundary128)
theorem boundary130 : Borders true [g130, g131] sides := by
  apply verify
  decide +kernel
theorem boundary132 : Borders true [g132, g133] sides := by
  apply verify
  decide +kernel
theorem boundary134 : Borders true [g134, g135] sides := by
  apply verify
  decide +kernel
theorem boundary136 : Borders true [g136, g137] sides := by
  apply verify
  decide +kernel
theorem boundary138 : Borders true [g138, g139] sides := by
  apply verify
  decide +kernel
theorem border130 : Borders true block130 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary130 boundary132) boundary134) boundary136) boundary138)
theorem boundary140 : Borders true [g140, g141] sides := by
  apply verify
  decide +kernel
theorem boundary142 : Borders true [g142, g143] sides := by
  apply verify
  decide +kernel
theorem boundary144 : Borders true [g144, g145] sides := by
  apply verify
  decide +kernel
theorem boundary146 : Borders true [g146, g147] sides := by
  apply verify
  decide +kernel
theorem boundary148 : Borders true [g148, g149] sides := by
  apply verify
  decide +kernel
theorem border140 : Borders true block140 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary140 boundary142) boundary144) boundary146) boundary148)
end Reservations.DonorTickets.Present
