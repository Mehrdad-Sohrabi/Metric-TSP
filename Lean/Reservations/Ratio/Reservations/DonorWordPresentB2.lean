import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary60 : Borders true [g60, g61] sides := by
  apply verify
  decide +kernel
theorem boundary62 : Borders true [g62, g63] sides := by
  apply verify
  decide +kernel
theorem boundary64 : Borders true [g64, g65] sides := by
  apply verify
  decide +kernel
theorem boundary66 : Borders true [g66, g67] sides := by
  apply verify
  decide +kernel
theorem boundary68 : Borders true [g68, g69] sides := by
  apply verify
  decide +kernel
theorem border60 : Borders true block60 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary60 boundary62) boundary64) boundary66) boundary68)
theorem boundary70 : Borders true [g70, g71] sides := by
  apply verify
  decide +kernel
theorem boundary72 : Borders true [g72, g73] sides := by
  apply verify
  decide +kernel
theorem boundary74 : Borders true [g74, g75] sides := by
  apply verify
  decide +kernel
theorem boundary76 : Borders true [g76, g77] sides := by
  apply verify
  decide +kernel
theorem boundary78 : Borders true [g78, g79] sides := by
  apply verify
  decide +kernel
theorem border70 : Borders true block70 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary70 boundary72) boundary74) boundary76) boundary78)
theorem boundary80 : Borders true [g80, g81] sides := by
  apply verify
  decide +kernel
theorem boundary82 : Borders true [g82, g83] sides := by
  apply verify
  decide +kernel
theorem boundary84 : Borders true [g84, g85] sides := by
  apply verify
  decide +kernel
theorem boundary86 : Borders true [g86, g87] sides := by
  apply verify
  decide +kernel
theorem boundary88 : Borders true [g88, g89] sides := by
  apply verify
  decide +kernel
theorem border80 : Borders true block80 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary80 boundary82) boundary84) boundary86) boundary88)
end Reservations.DonorTickets.Present
