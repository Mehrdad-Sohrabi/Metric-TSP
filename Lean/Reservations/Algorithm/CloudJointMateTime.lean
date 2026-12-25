import CloudJointMateBuy
import CloudJointDistrictTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computational cost of the prefix graph and the whole cart -/
namespace Reservations.Paper.Cable.Mate
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

abbrev contactCode := encPair encRat (encPair encNat indexCode)
abbrev forestCode := encList contactCode
abbrev orderCode := encPair OldRows.sampleCode Market.saleCode
abbrev runCode := encPair OldRows.programCode forestCode
abbrev siteCode := encPair runCode OldRows.sampleCode

section
attribute [local irreducible] encRat encPair encNat encUnary encBits encList encBool Column.mu
attribute [local irreducible] OldRows.prior OldRows.sequence Market.purchaseIn

theorem current_poly :
    ComputableInPolyTime (fun p : Forest × OldRows.Sample => current p.1 p.2)
      (encPair forestCode OldRows.sampleCode) linksCode := by
  have s := fst OldRows.sampleCode contactCode
  have v := snd OldRows.sampleCode contactCode
  have test := decide_eq' (rat_mul' (const Column.mu) v.fst') s.fst'.snd'.fst'
  have rows := filterWith test (snd forestCode OldRows.sampleCode) (fst forestCode OldRows.sampleCode)
  have e := (id' (encIn:=contactCode)).snd'.snd'
  have swap := e.snd'.prod e.fst'
  have pair := (cons indexCode).comp (e.prod ((cons indexCode).comp (swap.prod (const []))))
  exact (flatten indexCode).comp ((ComputableInPolyTime.map pair).comp rows)

attribute [local irreducible] current

theorem prior_poly :
    ComputableInPolyTime (fun p : (OldRows.Program × Forest) × OldRows.Sample =>
      prior p.1.1 p.1.2 p.2) siteCode linksCode := by
  have x := fst runCode OldRows.sampleCode
  have s := snd runCode OldRows.sampleCode
  have v := x.fst'.fst'.fst'
  have a := OldRows.sequence_poly.comp x.fst'.snd'
  have old := OldRows.prior_poly.comp ((v.prod a).prod s)
  exact (listAppend indexCode).comp (old.prod (current_poly.comp (x.snd'.prod s)))

attribute [local irreducible] prior

theorem district_poly :
    ComputableInPolyTime (fun p : (OldRows.Program × Forest) × OldRows.Sample =>
      district p.1.1 p.1.2 p.2) siteCode Market.districtCode := by
  have x := fst runCode OldRows.sampleCode
  have s := snd runCode OldRows.sampleCode
  have scene := x.fst'.fst'.fst'.prod (s.fst'.snd'.fst'.prod s.snd'.fst'.fst')
  exact scene.prod (s.snd'.fst'.snd'.fst'.prod prior_poly)

theorem buy_poly :
    ComputableInPolyTime (fun p : (OldRows.Program × Forest) × OldRows.Sample =>
      buy p.1.1 p.1.2 p.2) siteCode Market.saleCode :=
  Market.purchaseIn_poly.comp district_poly

attribute [local irreducible] buy

theorem all_poly :
    ComputableInPolyTime (fun p : OldRows.Program × Forest => all p.1 p.2)
      runCode (encList orderCode) :=
  mapWith ((snd runCode OldRows.sampleCode).prod buy_poly) id'
    (OldRows.sequence_poly.comp (fst OldRows.programCode forestCode).snd')

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.all_poly
