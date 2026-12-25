import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge180 : validEdges false [p180, p181] ports := by
  apply edge_batch
  decide +kernel
theorem edge182 : validEdges false [p182, p183] ports := by
  apply edge_batch
  decide +kernel
theorem edge184 : validEdges false [p184, p185] ports := by
  apply edge_batch
  decide +kernel
theorem edge186 : validEdges false [p186, p187] ports := by
  apply edge_batch
  decide +kernel
theorem edge188 : validEdges false [p188, p189] ports := by
  apply edge_batch
  decide +kernel
theorem edge190 : validEdges false [p190, p191] ports := by
  apply edge_batch
  decide +kernel
theorem segment15 : validEdges false part15 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge180 edge182) edge184) edge186) edge188) edge190)
theorem edge192 : validEdges false [p192, p193] ports := by
  apply edge_batch
  decide +kernel
theorem edge194 : validEdges false [p194, p195] ports := by
  apply edge_batch
  decide +kernel
theorem edge196 : validEdges false [p196, p197] ports := by
  apply edge_batch
  decide +kernel
theorem edge198 : validEdges false [p198, p199] ports := by
  apply edge_batch
  decide +kernel
theorem edge200 : validEdges false [p200, p201] ports := by
  apply edge_batch
  decide +kernel
theorem edge202 : validEdges false [p202, p203] ports := by
  apply edge_batch
  decide +kernel
theorem segment16 : validEdges false part16 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge192 edge194) edge196) edge198) edge200) edge202)
theorem edge204 : validEdges false [p204, p205] ports := by
  apply edge_batch
  decide +kernel
theorem edge206 : validEdges false [p206, p207] ports := by
  apply edge_batch
  decide +kernel
theorem edge208 : validEdges false [p208, p209] ports := by
  apply edge_batch
  decide +kernel
theorem edge210 : validEdges false [p210, p211] ports := by
  apply edge_batch
  decide +kernel
theorem edge212 : validEdges false [p212] ports := by
  apply edge_batch
  decide +kernel
theorem segment17 : validEdges false part17 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false edge204 edge206) edge208) edge210) edge212)
end Reservations.DonorTickets.Absent
