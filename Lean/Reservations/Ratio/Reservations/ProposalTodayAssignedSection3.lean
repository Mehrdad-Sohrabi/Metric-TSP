import Reservations.ProposalTodayAssignedSection2
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Vertex
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000


set_option maxHeartbeats 90000000 in
theorem chunk2 : ((Sites.headRows.drop 44).take 22).all rowTest = true := by decide +kernel

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.chunk2
