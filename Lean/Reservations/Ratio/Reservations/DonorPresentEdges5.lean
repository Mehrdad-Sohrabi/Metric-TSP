import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge180 : validEdges true [p180, p181] ports := by
  apply edge_batch
  decide +kernel
theorem edge182 : validEdges true [p182, p183] ports := by
  apply edge_batch
  decide +kernel
theorem edge184 : validEdges true [p184, p185] ports := by
  apply edge_batch
  decide +kernel
theorem edge186 : validEdges true [p186, p187] ports := by
  apply edge_batch
  decide +kernel
theorem edge188 : validEdges true [p188, p189] ports := by
  apply edge_batch
  decide +kernel
theorem edge190 : validEdges true [p190, p191] ports := by
  apply edge_batch
  decide +kernel
theorem segment15 : validEdges true part15 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge180 edge182) edge184) edge186) edge188) edge190)
theorem edge192 : validEdges true [p192, p193] ports := by
  apply edge_batch
  decide +kernel
theorem edge194 : validEdges true [p194, p195] ports := by
  apply edge_batch
  decide +kernel
theorem edge196 : validEdges true [p196] ports := by
  apply edge_batch
  decide +kernel
theorem segment16 : validEdges true part16 ports :=
  (edge_append true (edge_append true edge192 edge194) edge196)
end Reservations.DonorTickets.Present
