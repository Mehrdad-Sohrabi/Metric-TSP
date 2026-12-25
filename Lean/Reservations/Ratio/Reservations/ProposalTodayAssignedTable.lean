import Reservations.ProposalTodayAssignedSection7
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Vertex
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

/-! # Exhaustion of the assigned table -/
private theorem join_chunks {l : List Sites.HeadRow}
    (a : (l.take 22).all rowTest = true) (b : (l.drop 22).all rowTest = true) :
    l.all rowTest = true := by
  simpa only [List.take_append_drop] using
    (show (l.take 22 ++ l.drop 22).all rowTest = true by rw [List.all_append,a,b]; rfl)

theorem prices_checked : Sites.headRows.all rowTest = true := by
  have next {k : ℕ}
      (a : ((Sites.headRows.drop k).take 22).all rowTest = true)
      (b : (Sites.headRows.drop (k+22)).all rowTest = true) :
      (Sites.headRows.drop k).all rowTest = true :=
    join_chunks a (by rw [List.drop_drop];exact b)
  exact join_chunks chunk0 (next chunk1 (next chunk2 (next chunk3 (next chunk4
    (next chunk5 chunk6)))))

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.prices_checked
