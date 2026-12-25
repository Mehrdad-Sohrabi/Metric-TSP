import Reservations.DonorWordPresent
namespace Reservations.DonorTickets.Present
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary90 : Borders true [g90, g91] sides := by
  apply verify
  decide +kernel
theorem boundary92 : Borders true [g92, g93] sides := by
  apply verify
  decide +kernel
theorem boundary94 : Borders true [g94, g95] sides := by
  apply verify
  decide +kernel
theorem boundary96 : Borders true [g96, g97] sides := by
  apply verify
  decide +kernel
theorem boundary98 : Borders true [g98, g99] sides := by
  apply verify
  decide +kernel
theorem border90 : Borders true block90 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary90 boundary92) boundary94) boundary96) boundary98)
theorem boundary100 : Borders true [g100, g101] sides := by
  apply verify
  decide +kernel
theorem boundary102 : Borders true [g102, g103] sides := by
  apply verify
  decide +kernel
theorem boundary104 : Borders true [g104, g105] sides := by
  apply verify
  decide +kernel
theorem boundary106 : Borders true [g106, g107] sides := by
  apply verify
  decide +kernel
theorem boundary108 : Borders true [g108, g109] sides := by
  apply verify
  decide +kernel
theorem border100 : Borders true block100 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary100 boundary102) boundary104) boundary106) boundary108)
theorem boundary110 : Borders true [g110, g111] sides := by
  apply verify
  decide +kernel
theorem boundary112 : Borders true [g112, g113] sides := by
  apply verify
  decide +kernel
theorem boundary114 : Borders true [g114, g115] sides := by
  apply verify
  decide +kernel
theorem boundary116 : Borders true [g116, g117] sides := by
  apply verify
  decide +kernel
theorem boundary118 : Borders true [g118, g119] sides := by
  apply verify
  decide +kernel
theorem border110 : Borders true block110 sides :=
  (Score.join true (Score.join true (Score.join true (Score.join true boundary110 boundary112) boundary114) boundary116) boundary118)
end Reservations.DonorTickets.Present
