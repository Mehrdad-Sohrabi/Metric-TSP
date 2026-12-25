import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary180 : Borders true [g180, g181] sides := by
  apply verify
  decide +kernel
theorem boundary182 : Borders true [g182, g183] sides := by
  apply verify
  decide +kernel
theorem boundary184 : Borders true [g184, g185] sides := by
  apply verify
  decide +kernel
theorem boundary186 : Borders true [g186, g187] sides := by
  apply verify
  decide +kernel
theorem boundary188 : Borders true [g188, g189] sides := by
  apply verify
  decide +kernel
theorem border180 : Borders true block180 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary180 boundary182) boundary184) boundary186) boundary188)
theorem boundary190 : Borders true [g190, g191] sides := by
  apply verify
  decide +kernel
theorem boundary192 : Borders true [g192, g193] sides := by
  apply verify
  decide +kernel
theorem boundary194 : Borders true [g194, g195] sides := by
  apply verify
  decide +kernel
theorem boundary196 : Borders true [g196] sides := by
  apply verify
  decide +kernel
theorem border190 : Borders true block190 sides :=
  (Score.join true (Score.join true (Score.join true boundary190 boundary192) boundary194) boundary196)
end Reservations.DonorTickets.Present
