import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge144 : validEdges true [p144, p145] ports := by
  apply edge_batch
  decide +kernel
theorem edge146 : validEdges true [p146, p147] ports := by
  apply edge_batch
  decide +kernel
theorem edge148 : validEdges true [p148, p149] ports := by
  apply edge_batch
  decide +kernel
theorem edge150 : validEdges true [p150, p151] ports := by
  apply edge_batch
  decide +kernel
theorem edge152 : validEdges true [p152, p153] ports := by
  apply edge_batch
  decide +kernel
theorem edge154 : validEdges true [p154, p155] ports := by
  apply edge_batch
  decide +kernel
theorem segment12 : validEdges true part12 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge144 edge146) edge148) edge150) edge152) edge154)
theorem edge156 : validEdges true [p156, p157] ports := by
  apply edge_batch
  decide +kernel
theorem edge158 : validEdges true [p158, p159] ports := by
  apply edge_batch
  decide +kernel
theorem edge160 : validEdges true [p160, p161] ports := by
  apply edge_batch
  decide +kernel
theorem edge162 : validEdges true [p162, p163] ports := by
  apply edge_batch
  decide +kernel
theorem edge164 : validEdges true [p164, p165] ports := by
  apply edge_batch
  decide +kernel
theorem edge166 : validEdges true [p166, p167] ports := by
  apply edge_batch
  decide +kernel
theorem segment13 : validEdges true part13 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge156 edge158) edge160) edge162) edge164) edge166)
theorem edge168 : validEdges true [p168, p169] ports := by
  apply edge_batch
  decide +kernel
theorem edge170 : validEdges true [p170, p171] ports := by
  apply edge_batch
  decide +kernel
theorem edge172 : validEdges true [p172, p173] ports := by
  apply edge_batch
  decide +kernel
theorem edge174 : validEdges true [p174, p175] ports := by
  apply edge_batch
  decide +kernel
theorem edge176 : validEdges true [p176, p177] ports := by
  apply edge_batch
  decide +kernel
theorem edge178 : validEdges true [p178, p179] ports := by
  apply edge_batch
  decide +kernel
theorem segment14 : validEdges true part14 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge168 edge170) edge172) edge174) edge176) edge178)
end Reservations.DonorTickets.Present
