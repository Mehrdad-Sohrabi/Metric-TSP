import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge0 : validEdges false [p0, p1] ports := by
  apply edge_batch
  decide +kernel
theorem edge2 : validEdges false [p2, p3] ports := by
  apply edge_batch
  decide +kernel
theorem edge4 : validEdges false [p4, p5] ports := by
  apply edge_batch
  decide +kernel
theorem edge6 : validEdges false [p6, p7] ports := by
  apply edge_batch
  decide +kernel
theorem edge8 : validEdges false [p8, p9] ports := by
  apply edge_batch
  decide +kernel
theorem edge10 : validEdges false [p10, p11] ports := by
  apply edge_batch
  decide +kernel
theorem segment0 : validEdges false part0 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge0 edge2) edge4) edge6) edge8) edge10)
theorem edge12 : validEdges false [p12, p13] ports := by
  apply edge_batch
  decide +kernel
theorem edge14 : validEdges false [p14, p15] ports := by
  apply edge_batch
  decide +kernel
theorem edge16 : validEdges false [p16, p17] ports := by
  apply edge_batch
  decide +kernel
theorem edge18 : validEdges false [p18, p19] ports := by
  apply edge_batch
  decide +kernel
theorem edge20 : validEdges false [p20, p21] ports := by
  apply edge_batch
  decide +kernel
theorem edge22 : validEdges false [p22, p23] ports := by
  apply edge_batch
  decide +kernel
theorem segment1 : validEdges false part1 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge12 edge14) edge16) edge18) edge20) edge22)
theorem edge24 : validEdges false [p24, p25] ports := by
  apply edge_batch
  decide +kernel
theorem edge26 : validEdges false [p26, p27] ports := by
  apply edge_batch
  decide +kernel
theorem edge28 : validEdges false [p28, p29] ports := by
  apply edge_batch
  decide +kernel
theorem edge30 : validEdges false [p30, p31] ports := by
  apply edge_batch
  decide +kernel
theorem edge32 : validEdges false [p32, p33] ports := by
  apply edge_batch
  decide +kernel
theorem edge34 : validEdges false [p34, p35] ports := by
  apply edge_batch
  decide +kernel
theorem segment2 : validEdges false part2 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge24 edge26) edge28) edge30) edge32) edge34)
end Reservations.DonorTickets.Absent
