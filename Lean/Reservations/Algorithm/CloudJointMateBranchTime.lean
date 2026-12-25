import CloudJointMateBranch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Composed time bound for the complete mate branch from the common
physical offer. The number of real thresholds need not be known. -/

namespace Reservations.Paper.Cable.Mate.Post
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime ChoicesAt
set_option maxHeartbeats 1900000
set_option maxRecDepth 11600

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat encBits
  Due.entries Due.agenda Due.edits Due.purchases Due.shifts
  Refund.make Refund.core ordinary play finish Reservations.Price.run

theorem purchasesAt_poly : ComputableInPolyTime purchasesAt Due.trialCode forestCode :=
  Due.purchases_poly.comp ((id' (encIn:=Due.trialCode)).fst'.fst'.fst'.fst'.prod Due.entries_poly)

attribute [local irreducible] purchasesAt

theorem basis_poly : ComputableInPolyTime basis Due.trialCode linksCode :=
  Refund.core_poly.comp ((Refund.make_poly.comp (id'.prod purchasesAt_poly)).prod
    (Due.edits_poly.comp (id'.prod Due.entries_poly)))

attribute [local irreducible] basis

theorem setup_poly : ComputableInPolyTime setup Due.trialCode allCode := by
  have b := id' (encIn:=Due.trialCode)
  have book := b.prod Due.entries_poly
  have ord := ordinary_poly.comp (b.fst'.prod purchasesAt_poly)
  exact ((book.prod basis_poly).prod (Due.agenda_poly.comp book)).prod ord

attribute [local irreducible] setup
variable {step : Pulse} {bank : Stage → Rows} (time : Timed step)
    (small : Bounded step bank) (hb : ComputableInPolyTime bank stageCode linksCode)
include time small hb

theorem output_poly : ComputableInPolyTime (output step) Due.trialCode (encPair linksCode srcsCode) := by
  have book := (id' (encIn:=Due.trialCode)).prod Due.entries_poly
  have final := (play_poly time small hb).comp setup_poly
  exact finish_poly.comp (((book.prod purchasesAt_poly).prod (Due.agenda_poly.comp book)).prod final)

attribute [local irreducible] output

theorem tour_poly : ComputableInPolyTime (fun p : Offer × ℚ => tour step p.1 p.2)
    (encPair offerCode encRat) natEncoding := by
  have offer := fst offerCode encRat
  exact Reservations.Price.run_poly.comp (offer.fst'.prod
    ((output_poly time small hb).comp (offer.snd'.prod (snd offerCode encRat))))

attribute [local irreducible] tour

theorem candidates_poly : ComputableInPolyTime (candidates step) offerCode (encList natEncoding) :=
  mapWith (tour_poly time small hb) id' (Due.shifts_poly.comp (snd matrixEncoding OldRows.programCode))
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.candidates_poly
