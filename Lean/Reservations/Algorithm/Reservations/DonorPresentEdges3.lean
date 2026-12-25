import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge108 : validEdges true [p108, p109] ports := by
  apply edge_batch
  decide +kernel
theorem edge110 : validEdges true [p110, p111] ports := by
  apply edge_batch
  decide +kernel
theorem edge112 : validEdges true [p112, p113] ports := by
  apply edge_batch
  decide +kernel
theorem edge114 : validEdges true [p114, p115] ports := by
  apply edge_batch
  decide +kernel
theorem edge116 : validEdges true [p116, p117] ports := by
  apply edge_batch
  decide +kernel
theorem edge118 : validEdges true [p118, p119] ports := by
  apply edge_batch
  decide +kernel
theorem segment9 : validEdges true part9 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge108 edge110) edge112) edge114) edge116) edge118)
theorem edge120 : validEdges true [p120, p121] ports := by
  apply edge_batch
  decide +kernel
theorem edge122 : validEdges true [p122, p123] ports := by
  apply edge_batch
  decide +kernel
theorem edge124 : validEdges true [p124, p125] ports := by
  apply edge_batch
  decide +kernel
theorem edge126 : validEdges true [p126, p127] ports := by
  apply edge_batch
  decide +kernel
theorem edge128 : validEdges true [p128, p129] ports := by
  apply edge_batch
  decide +kernel
theorem edge130 : validEdges true [p130, p131] ports := by
  apply edge_batch
  decide +kernel
theorem segment10 : validEdges true part10 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge120 edge122) edge124) edge126) edge128) edge130)
theorem edge132 : validEdges true [p132, p133] ports := by
  apply edge_batch
  decide +kernel
theorem edge134 : validEdges true [p134, p135] ports := by
  apply edge_batch
  decide +kernel
theorem edge136 : validEdges true [p136, p137] ports := by
  apply edge_batch
  decide +kernel
theorem edge138 : validEdges true [p138, p139] ports := by
  apply edge_batch
  decide +kernel
theorem edge140 : validEdges true [p140, p141] ports := by
  apply edge_batch
  decide +kernel
theorem edge142 : validEdges true [p142, p143] ports := by
  apply edge_batch
  decide +kernel
theorem segment11 : validEdges true part11 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge132 edge134) edge136) edge138) edge140) edge142)
end Reservations.DonorTickets.Present
