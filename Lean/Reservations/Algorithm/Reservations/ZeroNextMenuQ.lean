import Reservations.ZeroNextMenuChecks
/-! # §13. Exact overlap tariffs for both orders of each P,Q incidence -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index
open DonorTickets
set_option maxHeartbeats 26000000
set_option maxRecDepth 23000

theorem overlap_price (r : Index) :
    QSingle.Pays r.label.col (r.sheet true).full.side.port r.label.form.charge := by
  cases r <;> apply QSingle.pays <;> decide +kernel
end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index.overlap_price
