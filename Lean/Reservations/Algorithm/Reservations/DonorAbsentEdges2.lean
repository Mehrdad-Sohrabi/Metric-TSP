import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge72 : validEdges false [p72, p73] ports := by
  apply edge_batch
  decide +kernel
theorem edge74 : validEdges false [p74, p75] ports := by
  apply edge_batch
  decide +kernel
theorem edge76 : validEdges false [p76, p77] ports := by
  apply edge_batch
  decide +kernel
theorem edge78 : validEdges false [p78, p79] ports := by
  apply edge_batch
  decide +kernel
theorem edge80 : validEdges false [p80, p81] ports := by
  apply edge_batch
  decide +kernel
theorem edge82 : validEdges false [p82, p83] ports := by
  apply edge_batch
  decide +kernel
theorem segment6 : validEdges false part6 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge72 edge74) edge76) edge78) edge80) edge82)
theorem edge84 : validEdges false [p84, p85] ports := by
  apply edge_batch
  decide +kernel
theorem edge86 : validEdges false [p86, p87] ports := by
  apply edge_batch
  decide +kernel
theorem edge88 : validEdges false [p88, p89] ports := by
  apply edge_batch
  decide +kernel
theorem edge90 : validEdges false [p90, p91] ports := by
  apply edge_batch
  decide +kernel
theorem edge92 : validEdges false [p92, p93] ports := by
  apply edge_batch
  decide +kernel
theorem edge94 : validEdges false [p94, p95] ports := by
  apply edge_batch
  decide +kernel
theorem segment7 : validEdges false part7 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge84 edge86) edge88) edge90) edge92) edge94)
theorem edge96 : validEdges false [p96, p97] ports := by
  apply edge_batch
  decide +kernel
theorem edge98 : validEdges false [p98, p99] ports := by
  apply edge_batch
  decide +kernel
theorem edge100 : validEdges false [p100, p101] ports := by
  apply edge_batch
  decide +kernel
theorem edge102 : validEdges false [p102, p103] ports := by
  apply edge_batch
  decide +kernel
theorem edge104 : validEdges false [p104, p105] ports := by
  apply edge_batch
  decide +kernel
theorem edge106 : validEdges false [p106, p107] ports := by
  apply edge_batch
  decide +kernel
theorem segment8 : validEdges false part8 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge96 edge98) edge100) edge102) edge104) edge106)
end Reservations.DonorTickets.Absent
