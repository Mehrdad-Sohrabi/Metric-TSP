import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge144 : validEdges false [p144, p145] ports := by
  apply edge_batch
  decide +kernel
theorem edge146 : validEdges false [p146, p147] ports := by
  apply edge_batch
  decide +kernel
theorem edge148 : validEdges false [p148, p149] ports := by
  apply edge_batch
  decide +kernel
theorem edge150 : validEdges false [p150, p151] ports := by
  apply edge_batch
  decide +kernel
theorem edge152 : validEdges false [p152, p153] ports := by
  apply edge_batch
  decide +kernel
theorem edge154 : validEdges false [p154, p155] ports := by
  apply edge_batch
  decide +kernel
theorem segment12 : validEdges false part12 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge144 edge146) edge148) edge150) edge152) edge154)
theorem edge156 : validEdges false [p156, p157] ports := by
  apply edge_batch
  decide +kernel
theorem edge158 : validEdges false [p158, p159] ports := by
  apply edge_batch
  decide +kernel
theorem edge160 : validEdges false [p160, p161] ports := by
  apply edge_batch
  decide +kernel
theorem edge162 : validEdges false [p162, p163] ports := by
  apply edge_batch
  decide +kernel
theorem edge164 : validEdges false [p164, p165] ports := by
  apply edge_batch
  decide +kernel
theorem edge166 : validEdges false [p166, p167] ports := by
  apply edge_batch
  decide +kernel
theorem segment13 : validEdges false part13 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge156 edge158) edge160) edge162) edge164) edge166)
theorem edge168 : validEdges false [p168, p169] ports := by
  apply edge_batch
  decide +kernel
theorem edge170 : validEdges false [p170, p171] ports := by
  apply edge_batch
  decide +kernel
theorem edge172 : validEdges false [p172, p173] ports := by
  apply edge_batch
  decide +kernel
theorem edge174 : validEdges false [p174, p175] ports := by
  apply edge_batch
  decide +kernel
theorem edge176 : validEdges false [p176, p177] ports := by
  apply edge_batch
  decide +kernel
theorem edge178 : validEdges false [p178, p179] ports := by
  apply edge_batch
  decide +kernel
theorem segment14 : validEdges false part14 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge168 edge170) edge172) edge174) edge176) edge178)
end Reservations.DonorTickets.Absent
