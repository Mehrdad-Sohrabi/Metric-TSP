import Reservations.ProposalTodaySection2

noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxRecDepth 30000

set_option maxHeartbeats 85000000 in
theorem chunk2 : ((Sites.headRows.drop 52).take 26).all checkRow = true := by decide +kernel

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.chunk2
