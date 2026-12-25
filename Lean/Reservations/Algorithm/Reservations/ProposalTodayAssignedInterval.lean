import Reservations.ProposalTodayAssignedPoints
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Vertex
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

/-! # Extension from the two interval endpoints to every excess -/
theorem Points.interval {l E q c η f A B e : ℝ}
    (L : Points l l q c η f A B) (R : Points l E q c η f A B)
    (hl : l ≤ e) (hr : e ≤ E) : Points l e q c η f A B := by
  obtain ⟨t,ht,hu,rfl⟩ := weights hl hr
  constructor
  · convert (L.b1).mix R.b1 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b2).mix R.b2 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b3).mix R.b3 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b4).mix R.b4 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b5).mix R.b5 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b6).mix R.b6 zero_lt_one ht hu using 1 <;> ring
  · convert (L.b7).mix R.b7 zero_lt_one ht hu using 1 <;> ring
  · convert (L.c1).mix R.c1 zero_lt_one ht hu using 1 <;> ring
  · convert (L.c2).mix R.c2 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y1).mix R.y1 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y2).mix R.y2 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y3).mix R.y3 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y4).mix R.y4 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y5).mix R.y5 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y6).mix R.y6 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y7).mix R.y7 zero_lt_one ht hu using 1 <;> ring
  · convert (L.y8).mix R.y8 zero_lt_one ht hu using 1 <;> ring

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.Points.interval
