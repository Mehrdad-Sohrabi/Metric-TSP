import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary0 : Borders false [g0, g1] sides := by
  apply verify
  decide +kernel
theorem boundary2 : Borders false [g2, g3] sides := by
  apply verify
  decide +kernel
theorem boundary4 : Borders false [g4, g5] sides := by
  apply verify
  decide +kernel
theorem boundary6 : Borders false [g6, g7] sides := by
  apply verify
  decide +kernel
theorem boundary8 : Borders false [g8, g9] sides := by
  apply verify
  decide +kernel
theorem border0 : Borders false block0 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary0 boundary2) boundary4) boundary6) boundary8)
theorem boundary10 : Borders false [g10, g11] sides := by
  apply verify
  decide +kernel
theorem boundary12 : Borders false [g12, g13] sides := by
  apply verify
  decide +kernel
theorem boundary14 : Borders false [g14, g15] sides := by
  apply verify
  decide +kernel
theorem boundary16 : Borders false [g16, g17] sides := by
  apply verify
  decide +kernel
theorem boundary18 : Borders false [g18, g19] sides := by
  apply verify
  decide +kernel
theorem border10 : Borders false block10 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary10 boundary12) boundary14) boundary16) boundary18)
theorem boundary20 : Borders false [g20, g21] sides := by
  apply verify
  decide +kernel
theorem boundary22 : Borders false [g22, g23] sides := by
  apply verify
  decide +kernel
theorem boundary24 : Borders false [g24, g25] sides := by
  apply verify
  decide +kernel
theorem boundary26 : Borders false [g26, g27] sides := by
  apply verify
  decide +kernel
theorem boundary28 : Borders false [g28, g29] sides := by
  apply verify
  decide +kernel
theorem border20 : Borders false block20 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary20 boundary22) boundary24) boundary26) boundary28)
end Reservations.DonorTickets.Absent
