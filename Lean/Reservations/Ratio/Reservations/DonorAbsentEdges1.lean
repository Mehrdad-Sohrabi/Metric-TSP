import Reservations.DonorAbsent
import Reservations.DonorBatches
namespace Reservations.DonorTickets.Absent
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
theorem edge36 : validEdges false [p36, p37] ports := by
  apply edge_batch
  decide +kernel
theorem edge38 : validEdges false [p38, p39] ports := by
  apply edge_batch
  decide +kernel
theorem edge40 : validEdges false [p40, p41] ports := by
  apply edge_batch
  decide +kernel
theorem edge42 : validEdges false [p42, p43] ports := by
  apply edge_batch
  decide +kernel
theorem edge44 : validEdges false [p44, p45] ports := by
  apply edge_batch
  decide +kernel
theorem edge46 : validEdges false [p46, p47] ports := by
  apply edge_batch
  decide +kernel
theorem segment3 : validEdges false part3 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge36 edge38) edge40) edge42) edge44) edge46)
theorem edge48 : validEdges false [p48, p49] ports := by
  apply edge_batch
  decide +kernel
theorem edge50 : validEdges false [p50, p51] ports := by
  apply edge_batch
  decide +kernel
theorem edge52 : validEdges false [p52, p53] ports := by
  apply edge_batch
  decide +kernel
theorem edge54 : validEdges false [p54, p55] ports := by
  apply edge_batch
  decide +kernel
theorem edge56 : validEdges false [p56, p57] ports := by
  apply edge_batch
  decide +kernel
theorem edge58 : validEdges false [p58, p59] ports := by
  apply edge_batch
  decide +kernel
theorem segment4 : validEdges false part4 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge48 edge50) edge52) edge54) edge56) edge58)
theorem edge60 : validEdges false [p60, p61] ports := by
  apply edge_batch
  decide +kernel
theorem edge62 : validEdges false [p62, p63] ports := by
  apply edge_batch
  decide +kernel
theorem edge64 : validEdges false [p64, p65] ports := by
  apply edge_batch
  decide +kernel
theorem edge66 : validEdges false [p66, p67] ports := by
  apply edge_batch
  decide +kernel
theorem edge68 : validEdges false [p68, p69] ports := by
  apply edge_batch
  decide +kernel
theorem edge70 : validEdges false [p70, p71] ports := by
  apply edge_batch
  decide +kernel
theorem segment5 : validEdges false part5 ports :=
  (edge_append false (edge_append false (edge_append false (edge_append false (edge_append false edge60 edge62) edge64) edge66) edge68) edge70)
end Reservations.DonorTickets.Absent
