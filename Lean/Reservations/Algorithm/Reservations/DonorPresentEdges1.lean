import Reservations.DonorPresent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Present
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge36 : validEdges true [p36, p37] ports := by
  apply edge_batch
  decide +kernel
theorem edge38 : validEdges true [p38, p39] ports := by
  apply edge_batch
  decide +kernel
theorem edge40 : validEdges true [p40, p41] ports := by
  apply edge_batch
  decide +kernel
theorem edge42 : validEdges true [p42, p43] ports := by
  apply edge_batch
  decide +kernel
theorem edge44 : validEdges true [p44, p45] ports := by
  apply edge_batch
  decide +kernel
theorem edge46 : validEdges true [p46, p47] ports := by
  apply edge_batch
  decide +kernel
theorem segment3 : validEdges true part3 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge36 edge38) edge40) edge42) edge44) edge46)
theorem edge48 : validEdges true [p48, p49] ports := by
  apply edge_batch
  decide +kernel
theorem edge50 : validEdges true [p50, p51] ports := by
  apply edge_batch
  decide +kernel
theorem edge52 : validEdges true [p52, p53] ports := by
  apply edge_batch
  decide +kernel
theorem edge54 : validEdges true [p54, p55] ports := by
  apply edge_batch
  decide +kernel
theorem edge56 : validEdges true [p56, p57] ports := by
  apply edge_batch
  decide +kernel
theorem edge58 : validEdges true [p58, p59] ports := by
  apply edge_batch
  decide +kernel
theorem segment4 : validEdges true part4 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge48 edge50) edge52) edge54) edge56) edge58)
theorem edge60 : validEdges true [p60, p61] ports := by
  apply edge_batch
  decide +kernel
theorem edge62 : validEdges true [p62, p63] ports := by
  apply edge_batch
  decide +kernel
theorem edge64 : validEdges true [p64, p65] ports := by
  apply edge_batch
  decide +kernel
theorem edge66 : validEdges true [p66, p67] ports := by
  apply edge_batch
  decide +kernel
theorem edge68 : validEdges true [p68, p69] ports := by
  apply edge_batch
  decide +kernel
theorem edge70 : validEdges true [p70, p71] ports := by
  apply edge_batch
  decide +kernel
theorem segment5 : validEdges true part5 ports :=
  (edge_append true (edge_append true (edge_append true (edge_append true (edge_append true edge60 edge62) edge64) edge66) edge68) edge70)
end Reservations.DonorTickets.Present
