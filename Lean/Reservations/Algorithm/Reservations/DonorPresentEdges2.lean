import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge72 : validEdges true [p72, p73] ports := by
  apply edge_batch
  decide +kernel
theorem edge74 : validEdges true [p74, p75] ports := by
  apply edge_batch
  decide +kernel
theorem edge76 : validEdges true [p76, p77] ports := by
  apply edge_batch
  decide +kernel
theorem edge78 : validEdges true [p78, p79] ports := by
  apply edge_batch
  decide +kernel
theorem edge80 : validEdges true [p80, p81] ports := by
  apply edge_batch
  decide +kernel
theorem edge82 : validEdges true [p82, p83] ports := by
  apply edge_batch
  decide +kernel
theorem segment6 : validEdges true part6 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge72 edge74) edge76) edge78) edge80) edge82)
theorem edge84 : validEdges true [p84, p85] ports := by
  apply edge_batch
  decide +kernel
theorem edge86 : validEdges true [p86, p87] ports := by
  apply edge_batch
  decide +kernel
theorem edge88 : validEdges true [p88, p89] ports := by
  apply edge_batch
  decide +kernel
theorem edge90 : validEdges true [p90, p91] ports := by
  apply edge_batch
  decide +kernel
theorem edge92 : validEdges true [p92, p93] ports := by
  apply edge_batch
  decide +kernel
theorem edge94 : validEdges true [p94, p95] ports := by
  apply edge_batch
  decide +kernel
theorem segment7 : validEdges true part7 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge84 edge86) edge88) edge90) edge92) edge94)
theorem edge96 : validEdges true [p96, p97] ports := by
  apply edge_batch
  decide +kernel
theorem edge98 : validEdges true [p98, p99] ports := by
  apply edge_batch
  decide +kernel
theorem edge100 : validEdges true [p100, p101] ports := by
  apply edge_batch
  decide +kernel
theorem edge102 : validEdges true [p102, p103] ports := by
  apply edge_batch
  decide +kernel
theorem edge104 : validEdges true [p104, p105] ports := by
  apply edge_batch
  decide +kernel
theorem edge106 : validEdges true [p106, p107] ports := by
  apply edge_batch
  decide +kernel
theorem segment8 : validEdges true part8 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge96 edge98) edge100) edge102) edge104) edge106)
end Reservations.DonorTickets.Present
