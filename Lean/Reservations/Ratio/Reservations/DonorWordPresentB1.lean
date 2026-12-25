import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary30 : Borders true [g30, g31] sides := by
  apply verify
  decide +kernel
theorem boundary32 : Borders true [g32, g33] sides := by
  apply verify
  decide +kernel
theorem boundary34 : Borders true [g34, g35] sides := by
  apply verify
  decide +kernel
theorem boundary36 : Borders true [g36, g37] sides := by
  apply verify
  decide +kernel
theorem boundary38 : Borders true [g38, g39] sides := by
  apply verify
  decide +kernel
theorem border30 : Borders true block30 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary30 boundary32) boundary34) boundary36) boundary38)
theorem boundary40 : Borders true [g40, g41] sides := by
  apply verify
  decide +kernel
theorem boundary42 : Borders true [g42, g43] sides := by
  apply verify
  decide +kernel
theorem boundary44 : Borders true [g44, g45] sides := by
  apply verify
  decide +kernel
theorem boundary46 : Borders true [g46, g47] sides := by
  apply verify
  decide +kernel
theorem boundary48 : Borders true [g48, g49] sides := by
  apply verify
  decide +kernel
theorem border40 : Borders true block40 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary40 boundary42) boundary44) boundary46) boundary48)
theorem boundary50 : Borders true [g50, g51] sides := by
  apply verify
  decide +kernel
theorem boundary52 : Borders true [g52, g53] sides := by
  apply verify
  decide +kernel
theorem boundary54 : Borders true [g54, g55] sides := by
  apply verify
  decide +kernel
theorem boundary56 : Borders true [g56, g57] sides := by
  apply verify
  decide +kernel
theorem boundary58 : Borders true [g58, g59] sides := by
  apply verify
  decide +kernel
theorem border50 : Borders true block50 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary50 boundary52) boundary54) boundary56) boundary58)
end Reservations.DonorTickets.Present
