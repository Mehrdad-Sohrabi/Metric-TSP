import Reservations.ProposalTodaySection4

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxRecDepth 30000

set_option maxHeartbeats 85000000 in
theorem chunk4 : ((Sites.headRows.drop 104).take 26).all checkRow = true := by decide +kernel

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.chunk4
