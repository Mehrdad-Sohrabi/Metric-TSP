import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary90 : Borders false [g90, g91] sides := by
  apply verify
  decide +kernel
theorem boundary92 : Borders false [g92, g93] sides := by
  apply verify
  decide +kernel
theorem boundary94 : Borders false [g94, g95] sides := by
  apply verify
  decide +kernel
theorem boundary96 : Borders false [g96, g97] sides := by
  apply verify
  decide +kernel
theorem boundary98 : Borders false [g98, g99] sides := by
  apply verify
  decide +kernel
theorem border90 : Borders false block90 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary90 boundary92) boundary94) boundary96) boundary98)
theorem boundary100 : Borders false [g100, g101] sides := by
  apply verify
  decide +kernel
theorem boundary102 : Borders false [g102, g103] sides := by
  apply verify
  decide +kernel
theorem boundary104 : Borders false [g104, g105] sides := by
  apply verify
  decide +kernel
theorem boundary106 : Borders false [g106, g107] sides := by
  apply verify
  decide +kernel
theorem boundary108 : Borders false [g108, g109] sides := by
  apply verify
  decide +kernel
theorem border100 : Borders false block100 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary100 boundary102) boundary104) boundary106) boundary108)
theorem boundary110 : Borders false [g110, g111] sides := by
  apply verify
  decide +kernel
theorem boundary112 : Borders false [g112, g113] sides := by
  apply verify
  decide +kernel
theorem boundary114 : Borders false [g114, g115] sides := by
  apply verify
  decide +kernel
theorem boundary116 : Borders false [g116, g117] sides := by
  apply verify
  decide +kernel
theorem boundary118 : Borders false [g118, g119] sides := by
  apply verify
  decide +kernel
theorem border110 : Borders false block110 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary110 boundary112) boundary114) boundary116) boundary118)
end Reservations.DonorTickets.Absent
