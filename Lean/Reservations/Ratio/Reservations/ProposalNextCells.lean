import Reservations.ProposalNextCheck

namespace Reservations.Laminar.HeadSite.HighGrid
set_option maxHeartbeats 4000000
set_option maxRecDepth 7200
theorem certified (k : ℕ) (hk : k ≤ 19) : grid k = true := by
  interval_cases k
  · exact grid_zero
  all_goals decide +kernel
#print axioms certified
end Reservations.Laminar.HeadSite.HighGrid
