import Reservations.ProposalTodaySection6

/-! # Exhaustion of the full table by consecutive sections -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

private theorem join_chunks {l : List Sites.HeadRow}
    (a : (l.take 26).all checkRow = true) (b : (l.drop 26).all checkRow = true) :
    l.all checkRow = true := by
  simpa only [List.take_append_drop] using
    (show (l.take 26 ++ l.drop 26).all checkRow = true by rw [List.all_append,a,b]; rfl)

theorem prices_checked : Sites.headRows.all checkRow = true := by
  have next {k : ℕ}
      (a : ((Sites.headRows.drop k).take 26).all checkRow = true)
      (b : (Sites.headRows.drop (k+26)).all checkRow = true) :
      (Sites.headRows.drop k).all checkRow = true :=
    join_chunks a (by rw [List.drop_drop];exact b)
  exact join_chunks chunk0 (next chunk1 (next chunk2 (next chunk3 (next chunk4 chunk5))))

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.prices_checked
