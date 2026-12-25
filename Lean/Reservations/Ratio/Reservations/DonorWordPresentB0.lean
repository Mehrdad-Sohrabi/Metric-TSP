import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary0 : Borders true [g0, g1] sides := by
  apply verify
  decide +kernel
theorem boundary2 : Borders true [g2, g3] sides := by
  apply verify
  decide +kernel
theorem boundary4 : Borders true [g4, g5] sides := by
  apply verify
  decide +kernel
theorem boundary6 : Borders true [g6, g7] sides := by
  apply verify
  decide +kernel
theorem boundary8 : Borders true [g8, g9] sides := by
  apply verify
  decide +kernel
theorem border0 : Borders true block0 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary0 boundary2) boundary4) boundary6) boundary8)
theorem boundary10 : Borders true [g10, g11] sides := by
  apply verify
  decide +kernel
theorem boundary12 : Borders true [g12, g13] sides := by
  apply verify
  decide +kernel
theorem boundary14 : Borders true [g14, g15] sides := by
  apply verify
  decide +kernel
theorem boundary16 : Borders true [g16, g17] sides := by
  apply verify
  decide +kernel
theorem boundary18 : Borders true [g18, g19] sides := by
  apply verify
  decide +kernel
theorem border10 : Borders true block10 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary10 boundary12) boundary14) boundary16) boundary18)
theorem boundary20 : Borders true [g20, g21] sides := by
  apply verify
  decide +kernel
theorem boundary22 : Borders true [g22, g23] sides := by
  apply verify
  decide +kernel
theorem boundary24 : Borders true [g24, g25] sides := by
  apply verify
  decide +kernel
theorem boundary26 : Borders true [g26, g27] sides := by
  apply verify
  decide +kernel
theorem boundary28 : Borders true [g28, g29] sides := by
  apply verify
  decide +kernel
theorem border20 : Borders true block20 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary20 boundary22) boundary24) boundary26) boundary28)
end Reservations.DonorTickets.Present
