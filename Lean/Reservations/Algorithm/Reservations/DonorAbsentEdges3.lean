import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge108 : validEdges false [p108, p109] ports := by
  apply edge_batch
  decide +kernel
theorem edge110 : validEdges false [p110, p111] ports := by
  apply edge_batch
  decide +kernel
theorem edge112 : validEdges false [p112, p113] ports := by
  apply edge_batch
  decide +kernel
theorem edge114 : validEdges false [p114, p115] ports := by
  apply edge_batch
  decide +kernel
theorem edge116 : validEdges false [p116, p117] ports := by
  apply edge_batch
  decide +kernel
theorem edge118 : validEdges false [p118, p119] ports := by
  apply edge_batch
  decide +kernel
theorem segment9 : validEdges false part9 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge108 edge110) edge112) edge114) edge116) edge118)
theorem edge120 : validEdges false [p120, p121] ports := by
  apply edge_batch
  decide +kernel
theorem edge122 : validEdges false [p122, p123] ports := by
  apply edge_batch
  decide +kernel
theorem edge124 : validEdges false [p124, p125] ports := by
  apply edge_batch
  decide +kernel
theorem edge126 : validEdges false [p126, p127] ports := by
  apply edge_batch
  decide +kernel
theorem edge128 : validEdges false [p128, p129] ports := by
  apply edge_batch
  decide +kernel
theorem edge130 : validEdges false [p130, p131] ports := by
  apply edge_batch
  decide +kernel
theorem segment10 : validEdges false part10 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge120 edge122) edge124) edge126) edge128) edge130)
theorem edge132 : validEdges false [p132, p133] ports := by
  apply edge_batch
  decide +kernel
theorem edge134 : validEdges false [p134, p135] ports := by
  apply edge_batch
  decide +kernel
theorem edge136 : validEdges false [p136, p137] ports := by
  apply edge_batch
  decide +kernel
theorem edge138 : validEdges false [p138, p139] ports := by
  apply edge_batch
  decide +kernel
theorem edge140 : validEdges false [p140, p141] ports := by
  apply edge_batch
  decide +kernel
theorem edge142 : validEdges false [p142, p143] ports := by
  apply edge_batch
  decide +kernel
theorem segment11 : validEdges false part11 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge132 edge134) edge136) edge138) edge140) edge142)
end Reservations.DonorTickets.Absent
