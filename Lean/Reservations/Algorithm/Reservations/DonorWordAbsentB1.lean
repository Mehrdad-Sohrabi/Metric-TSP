import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary30 : Borders false [g30, g31] sides := by
  apply verify
  decide +kernel
theorem boundary32 : Borders false [g32, g33] sides := by
  apply verify
  decide +kernel
theorem boundary34 : Borders false [g34, g35] sides := by
  apply verify
  decide +kernel
theorem boundary36 : Borders false [g36, g37] sides := by
  apply verify
  decide +kernel
theorem boundary38 : Borders false [g38, g39] sides := by
  apply verify
  decide +kernel
theorem border30 : Borders false block30 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary30 boundary32) boundary34) boundary36) boundary38)
theorem boundary40 : Borders false [g40, g41] sides := by
  apply verify
  decide +kernel
theorem boundary42 : Borders false [g42, g43] sides := by
  apply verify
  decide +kernel
theorem boundary44 : Borders false [g44, g45] sides := by
  apply verify
  decide +kernel
theorem boundary46 : Borders false [g46, g47] sides := by
  apply verify
  decide +kernel
theorem boundary48 : Borders false [g48, g49] sides := by
  apply verify
  decide +kernel
theorem border40 : Borders false block40 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary40 boundary42) boundary44) boundary46) boundary48)
theorem boundary50 : Borders false [g50, g51] sides := by
  apply verify
  decide +kernel
theorem boundary52 : Borders false [g52, g53] sides := by
  apply verify
  decide +kernel
theorem boundary54 : Borders false [g54, g55] sides := by
  apply verify
  decide +kernel
theorem boundary56 : Borders false [g56, g57] sides := by
  apply verify
  decide +kernel
theorem boundary58 : Borders false [g58, g59] sides := by
  apply verify
  decide +kernel
theorem border50 : Borders false block50 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary50 boundary52) boundary54) boundary56) boundary58)
end Reservations.DonorTickets.Absent
