import Reservations.DonorWordAbsent
namespace Reservations.DonorTickets.Absent
open Score
set_option maxRecDepth 29000
set_option maxHeartbeats 45000000
theorem boundary180 : Borders false [g180, g181] sides := by
  apply verify
  decide +kernel
theorem boundary182 : Borders false [g182, g183] sides := by
  apply verify
  decide +kernel
theorem boundary184 : Borders false [g184, g185] sides := by
  apply verify
  decide +kernel
theorem boundary186 : Borders false [g186, g187] sides := by
  apply verify
  decide +kernel
theorem boundary188 : Borders false [g188, g189] sides := by
  apply verify
  decide +kernel
theorem border180 : Borders false block180 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary180 boundary182) boundary184) boundary186) boundary188)
theorem boundary190 : Borders false [g190, g191] sides := by
  apply verify
  decide +kernel
theorem boundary192 : Borders false [g192, g193] sides := by
  apply verify
  decide +kernel
theorem boundary194 : Borders false [g194, g195] sides := by
  apply verify
  decide +kernel
theorem boundary196 : Borders false [g196, g197] sides := by
  apply verify
  decide +kernel
theorem boundary198 : Borders false [g198, g199] sides := by
  apply verify
  decide +kernel
theorem border190 : Borders false block190 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary190 boundary192) boundary194) boundary196) boundary198)
theorem boundary200 : Borders false [g200, g201] sides := by
  apply verify
  decide +kernel
theorem boundary202 : Borders false [g202, g203] sides := by
  apply verify
  decide +kernel
theorem boundary204 : Borders false [g204, g205] sides := by
  apply verify
  decide +kernel
theorem boundary206 : Borders false [g206, g207] sides := by
  apply verify
  decide +kernel
theorem boundary208 : Borders false [g208, g209] sides := by
  apply verify
  decide +kernel
theorem border200 : Borders false block200 sides :=
  (Score.join false (Score.join false (Score.join false (Score.join false boundary200 boundary202) boundary204) boundary206) boundary208)
end Reservations.DonorTickets.Absent
