import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary150 : Borders true [g150, g151] sides := by
  apply verify
  decide +kernel
theorem boundary152 : Borders true [g152, g153] sides := by
  apply verify
  decide +kernel
theorem boundary154 : Borders true [g154, g155] sides := by
  apply verify
  decide +kernel
theorem boundary156 : Borders true [g156, g157] sides := by
  apply verify
  decide +kernel
theorem boundary158 : Borders true [g158, g159] sides := by
  apply verify
  decide +kernel
theorem border150 : Borders true block150 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary150 boundary152) boundary154) boundary156) boundary158)
theorem boundary160 : Borders true [g160, g161] sides := by
  apply verify
  decide +kernel
theorem boundary162 : Borders true [g162, g163] sides := by
  apply verify
  decide +kernel
theorem boundary164 : Borders true [g164, g165] sides := by
  apply verify
  decide +kernel
theorem boundary166 : Borders true [g166, g167] sides := by
  apply verify
  decide +kernel
theorem boundary168 : Borders true [g168, g169] sides := by
  apply verify
  decide +kernel
theorem border160 : Borders true block160 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary160 boundary162) boundary164) boundary166) boundary168)
theorem boundary170 : Borders true [g170, g171] sides := by
  apply verify
  decide +kernel
theorem boundary172 : Borders true [g172, g173] sides := by
  apply verify
  decide +kernel
theorem boundary174 : Borders true [g174, g175] sides := by
  apply verify
  decide +kernel
theorem boundary176 : Borders true [g176, g177] sides := by
  apply verify
  decide +kernel
theorem boundary178 : Borders true [g178, g179] sides := by
  apply verify
  decide +kernel
theorem border170 : Borders true block170 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary170 boundary172) boundary174) boundary176) boundary178)
end Reservations.DonorTickets.Present
