import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary60 : Borders false [g60, g61] sides := by
  apply verify
  decide +kernel
theorem boundary62 : Borders false [g62, g63] sides := by
  apply verify
  decide +kernel
theorem boundary64 : Borders false [g64, g65] sides := by
  apply verify
  decide +kernel
theorem boundary66 : Borders false [g66, g67] sides := by
  apply verify
  decide +kernel
theorem boundary68 : Borders false [g68, g69] sides := by
  apply verify
  decide +kernel
theorem border60 : Borders false block60 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary60 boundary62) boundary64) boundary66) boundary68)
theorem boundary70 : Borders false [g70, g71] sides := by
  apply verify
  decide +kernel
theorem boundary72 : Borders false [g72, g73] sides := by
  apply verify
  decide +kernel
theorem boundary74 : Borders false [g74, g75] sides := by
  apply verify
  decide +kernel
theorem boundary76 : Borders false [g76, g77] sides := by
  apply verify
  decide +kernel
theorem boundary78 : Borders false [g78, g79] sides := by
  apply verify
  decide +kernel
theorem border70 : Borders false block70 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary70 boundary72) boundary74) boundary76) boundary78)
theorem boundary80 : Borders false [g80, g81] sides := by
  apply verify
  decide +kernel
theorem boundary82 : Borders false [g82, g83] sides := by
  apply verify
  decide +kernel
theorem boundary84 : Borders false [g84, g85] sides := by
  apply verify
  decide +kernel
theorem boundary86 : Borders false [g86, g87] sides := by
  apply verify
  decide +kernel
theorem boundary88 : Borders false [g88, g89] sides := by
  apply verify
  decide +kernel
theorem border80 : Borders false block80 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary80 boundary82) boundary84) boundary86) boundary88)
end Reservations.DonorTickets.Absent
