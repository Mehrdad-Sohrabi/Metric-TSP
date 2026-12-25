import CloudKeepHead
import CloudFlexTime
import CloudFlexRouteTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Time to locate the designated child of an oriented paid link -/
namespace Reservations.Paper.Flex
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

abbrev nrCode := encPair encUnary encNat
abbrev addressCode := encPair nrCode nodesCode
abbrev tipCode := encPair addressCode (encPair routeCode encNat)
abbrev Tip := ((ℕ × ℕ) × Cells) × Route × ℕ

section
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem reaches_poly :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × Route => reaches p.1.1 p.1.2 p.2)
      (encPair nrCode routeCode) encBool := by
  have p := fst nrCode routeCode
  have q := snd nrCode routeCode
  have weights := (toSignal_poly.comp (p.snd'.prod q)).snd'
  exact rat_lt' (const 0) (mass_poly.comp ((p.fst'.prod q.fst'.fst').prod weights))

attribute [local irreducible] reaches atWall contained blocks

theorem representsHead_poly :
    ComputableInPolyTime (fun p : Tip × Cell =>
      representsHead p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair tipCode nodeCode) encBool := by
  have p := fst tipCode nodeCode
  have d := snd tipCode nodeCode
  have q := p.snd'.fst'
  have n := p.fst'.fst'.fst'
  have search := n.prod (d.prod q.fst'.fst')
  have noBlock := (listIsEmpty' nodeCode).comp (filterWith blocks_poly search p.fst'.snd')
  have live := reaches_poly.comp (p.fst'.fst'.prod q)
  have stop := atWall_poly.comp ((n.prod d).prod q)
  have test := ComputableInPolyTime.ite live stop (contains d p.snd'.snd')
  exact bool_and' (bool_and' (contained_poly.comp search) noBlock) test

theorem readHead_poly :
    ComputableInPolyTime (fun p : Tip =>
      readHead p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) tipCode nodeCode :=
  listHeadDWithInput (filterWith representsHead_poly id' (id' (encIn:=tipCode)).fst'.snd') (const [])

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.readHead_poly
