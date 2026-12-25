import Reservations.SpokeCoreTour
import Reservations.InterleavedRank

/-! # An interleaved restoration is a ranked restoration
Use the physical position as the primary key and the existing index
as the tie breaker. This keeps every allowed edge set unchanged. -/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 640000
variable {n m k : ℕ} {P : Plan n m} (E : Interleaved P k)

theorem rank_earlier (i : Fin k) : rankedBefore E.pos Fin.val i = Iio i := by
  ext j
  rw [rankedBefore,mem_filter,mem_Iio,and_iff_right (mem_univ j),Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact lt_of_not_ge fun le => (E.mono le).not_gt h
    · exact h
  · intro h
    rcases lt_or_eq_of_le (E.mono h.le) with h'|h'
    · exact .inl h'
    · exact .inr ⟨h',h⟩

def ranked : Ranked P k where
  core := E.core
  edge := E.edge
  U := E.U
  A := E.A
  B := E.B
  S := E.S
  pos := E.pos
  rank := Fin.val
  base := E.base
  joined := fun i => by rw [E.rank_earlier]; exact E.joined i
  parts := E.parts
  link := E.link
  allow := E.allow

end Reservations.Incidence.Plan.Interleaved
#print axioms Reservations.Incidence.Plan.Interleaved.ranked
