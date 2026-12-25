import CloudCoverGrouped
import CloudCoverLabelsTime
import CloudCoverPackage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading a list of directed pair records and the list of
extra edges with multiplicities from one threshold purchase. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

abbrev rowTagEnc := encPair pairEnc repairEnc
abbrev groupedEnc := encPair (encList rowTagEnc) (encList encNat)

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList
  primaryLabel tokenLabel solo

theorem putRow_time :
    ComputableInPolyTime (fun p : Display × Repair => putRow p.1 p.2)
      (encPair ledgerEnc repairEnc) rowTagEnc := by
  have o := fst ledgerEnc repairEnc
  have i := snd ledgerEnc repairEnc
  have l := primaryLabel_time.comp (o.prod i.fst'.fst')
  have r := primaryLabel_time.comp (o.prod i.fst'.snd')
  exact i.fst'.prod ((l.prod r).prod i.snd')

theorem grouped_time : ComputableInPolyTime grouped linkedEnc groupedEnc := by
  have o := fst ledgerEnc (encList repairEnc)
  have d := snd ledgerEnc (encList repairEnc)
  exact (mapWith putRow_time o d).prod
    ((ComputableInPolyTime.map tokenLabel_time).comp (solo_time.comp o))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.grouped_time
