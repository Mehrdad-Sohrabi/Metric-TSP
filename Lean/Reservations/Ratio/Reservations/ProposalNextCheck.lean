import Reservations.ProposalNextGrid
namespace Reservations.Laminar.HeadSite.HighGrid
set_option maxHeartbeats 500000
set_option maxRecDepth 7200
theorem grid_zero : grid 0 = true := by decide +kernel
#print axioms grid_zero
end Reservations.Laminar.HeadSite.HighGrid
