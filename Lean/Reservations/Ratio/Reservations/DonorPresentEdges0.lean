import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge0 : validEdges true [p0, p1] ports := by
  apply edge_batch
  decide +kernel
theorem edge2 : validEdges true [p2, p3] ports := by
  apply edge_batch
  decide +kernel
theorem edge4 : validEdges true [p4, p5] ports := by
  apply edge_batch
  decide +kernel
theorem edge6 : validEdges true [p6, p7] ports := by
  apply edge_batch
  decide +kernel
theorem edge8 : validEdges true [p8, p9] ports := by
  apply edge_batch
  decide +kernel
theorem edge10 : validEdges true [p10, p11] ports := by
  apply edge_batch
  decide +kernel
theorem segment0 : validEdges true part0 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge0 edge2) edge4) edge6) edge8) edge10)
theorem edge12 : validEdges true [p12, p13] ports := by
  apply edge_batch
  decide +kernel
theorem edge14 : validEdges true [p14, p15] ports := by
  apply edge_batch
  decide +kernel
theorem edge16 : validEdges true [p16, p17] ports := by
  apply edge_batch
  decide +kernel
theorem edge18 : validEdges true [p18, p19] ports := by
  apply edge_batch
  decide +kernel
theorem edge20 : validEdges true [p20, p21] ports := by
  apply edge_batch
  decide +kernel
theorem edge22 : validEdges true [p22, p23] ports := by
  apply edge_batch
  decide +kernel
theorem segment1 : validEdges true part1 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge12 edge14) edge16) edge18) edge20) edge22)
theorem edge24 : validEdges true [p24, p25] ports := by
  apply edge_batch
  decide +kernel
theorem edge26 : validEdges true [p26, p27] ports := by
  apply edge_batch
  decide +kernel
theorem edge28 : validEdges true [p28, p29] ports := by
  apply edge_batch
  decide +kernel
theorem edge30 : validEdges true [p30, p31] ports := by
  apply edge_batch
  decide +kernel
theorem edge32 : validEdges true [p32, p33] ports := by
  apply edge_batch
  decide +kernel
theorem edge34 : validEdges true [p34, p35] ports := by
  apply edge_batch
  decide +kernel
theorem segment2 : validEdges true part2 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge24 edge26) edge28) edge30) edge32) edge34)
end Reservations.DonorTickets.Present
