import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary150 : Borders false [g150, g151] sides := by
  apply verify
  decide +kernel
theorem boundary152 : Borders false [g152, g153] sides := by
  apply verify
  decide +kernel
theorem boundary154 : Borders false [g154, g155] sides := by
  apply verify
  decide +kernel
theorem boundary156 : Borders false [g156, g157] sides := by
  apply verify
  decide +kernel
theorem boundary158 : Borders false [g158, g159] sides := by
  apply verify
  decide +kernel
theorem border150 : Borders false block150 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary150 boundary152) boundary154) boundary156) boundary158)
theorem boundary160 : Borders false [g160, g161] sides := by
  apply verify
  decide +kernel
theorem boundary162 : Borders false [g162, g163] sides := by
  apply verify
  decide +kernel
theorem boundary164 : Borders false [g164, g165] sides := by
  apply verify
  decide +kernel
theorem boundary166 : Borders false [g166, g167] sides := by
  apply verify
  decide +kernel
theorem boundary168 : Borders false [g168, g169] sides := by
  apply verify
  decide +kernel
theorem border160 : Borders false block160 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary160 boundary162) boundary164) boundary166) boundary168)
theorem boundary170 : Borders false [g170, g171] sides := by
  apply verify
  decide +kernel
theorem boundary172 : Borders false [g172, g173] sides := by
  apply verify
  decide +kernel
theorem boundary174 : Borders false [g174, g175] sides := by
  apply verify
  decide +kernel
theorem boundary176 : Borders false [g176, g177] sides := by
  apply verify
  decide +kernel
theorem boundary178 : Borders false [g178, g179] sides := by
  apply verify
  decide +kernel
theorem border170 : Borders false block170 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary170 boundary172) boundary174) boundary176) boundary178)
end Reservations.DonorTickets.Absent
