import CloudJointMateFinish
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial running time through the full list of repair instructions. -/

namespace Reservations.Paper.Cable.Mate.Post
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime ChoicesAt
set_option maxHeartbeats 1900000
set_option maxRecDepth 11600

abbrev scheduleCode := encPair Due.bookCode Due.tableCode
abbrev finishCode := encPair (encPair (encPair Due.bookCode forestCode) Due.tableCode) linksCode

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat encBits
  Due.service Due.treeJob Mate.repair residual Receipt.pairs purchases retained receipts Receipt.tariff

theorem special_poly : ComputableInPolyTime special Due.pinMenuCode srcCode := by
  have q := id' (encIn:=Due.pinMenuCode)
  have u := Due.treeJob_poly.snd'.snd'
  have r := residual_poly.comp (q.fst'.snd'.prod u)
  exact (Mate.repair_poly.comp (q.fst'.prod u)).prod (u.prod (Receipt.pairs_poly.comp (u.prod r)))

attribute [local irreducible] special

theorem specials_poly : ComputableInPolyTime
    (fun p : (Due.Trial × List Due.Entry) × List Due.Entry => specials p.1.1 p.1.2 p.2)
    scheduleCode srcsCode :=
  mapWith (special_poly.comp Due.service_poly) (fst Due.bookCode Due.tableCode)
    ((listReverse Due.entryCode).comp (snd Due.bookCode Due.tableCode))

attribute [local irreducible] specials

theorem finish_poly : ComputableInPolyTime
    (fun p : (((Due.Trial × List Due.Entry) × Forest) × List Due.Entry) × Rows =>
      finish p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    finishCode (encPair linksCode srcsCode) := by
  have p := id' (encIn:=finishCode)
  have book := p.fst'.fst'.fst'
  have a := book.fst'.fst'
  have paid := a.prod p.fst'.fst'.snd'
  have kept := retained_poly.comp (paid.prod p.snd')
  have q := Receipt.tariff_poly.comp a.fst'.fst'
  have test := specials_poly.comp (book.prod p.fst'.snd')
  have normal := receipts_poly.comp ((q.prod kept).prod (purchases_poly.comp paid))
  exact ((listAppend indexCode).comp (p.snd'.prod kept)).prod
    ((listAppend srcCode).comp (test.prod normal))

end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.finish_poly
