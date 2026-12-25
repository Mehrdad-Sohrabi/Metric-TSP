import CloudKeepPolicyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Generating both mark lists in polynomial time -/
namespace Reservations.Paper.Flex.Sign
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1550000
set_option maxRecDepth 7000
abbrev rootSideCode := encPair encNat sideCode
abbrev selectCode := encPair siteCode (encPair encBool encBool)

section
attribute [local irreducible] encUnary encNat encRat encList encPair
attribute [local irreducible] datum high upper small mate available spare piece

theorem enabled_poly : ComputableInPolyTime (fun p : Site × Bool => enabled p.1 p.2)
    sideCode encBool := by
  have a := fst siteCode encBool
  have b := snd siteCode encBool
  have hi := bool_and' (upper_poly.comp a) (beq b (bool_not.comp (small_poly.comp a)))
  exact bool_or' hi (mate_poly.comp (a.prod (bool_not.comp b)))

theorem grant_poly : ComputableInPolyTime (fun p : Site × Bool => grant p.1 p.2)
    sideCode encBool := by
  have a := fst siteCode encBool
  have hi := bool_and' (upper_poly.comp a) (beq (snd siteCode encBool) (small_poly.comp a))
  exact bool_or' (bool_and' hi (spare_poly.comp a)) mate_poly

theorem clear_poly : ComputableInPolyTime (fun p : ℕ × Site => clear p.1 p.2)
    wallSiteCode encBool := by
  have a := (snd encNat siteCode).fst'
  have r := fst encNat siteCode
  exact bool_or' (contains a.fst'.fst' r) (contains a.snd'.fst' r)

theorem positive_poly : ComputableInPolyTime (fun p : ℕ × Site × Bool => positive p.1 p.2.1 p.2.2)
    rootSideCode encBool := by
  have s := snd encNat sideCode
  have r := fst encNat sideCode
  have on := bool_not.comp (contains (datum_poly.comp s).fst' r)
  have hc := bool_not.comp (clear_poly.comp (r.prod s.fst'))
  exact bool_and' on (bool_or' (bool_or' (piece_poly.comp s) (available_poly.comp s))
    (bool_and' hc (grant_poly.comp s)))

attribute [local irreducible] positive grant enabled clear

theorem choose_poly : ComputableInPolyTime (fun p : Site × Bool × Bool => choose p.1 p.2.1 p.2.2)
    selectCode nodesCode := by
  have a := (fst siteCode (encPair encBool encBool)).fst'
  have b := snd siteCode (encPair encBool encBool)
  have x := (cons nodeCode).comp (a.fst'.fst'.prod (const []))
  have y := (cons nodeCode).comp (a.snd'.fst'.prod (const []))
  exact (listAppend nodeCode).comp ((ComputableInPolyTime.ite b.fst' x (const [])).prod
    (ComputableInPolyTime.ite b.snd' y (const [])))

theorem sources_poly : ComputableInPolyTime sources siteCode nodesCode := by
  have a := id' (encIn:=siteCode)
  exact choose_poly.comp (a.prod ((enabled_poly.comp (a.prod (const false))).prod
    (enabled_poly.comp (a.prod (const true)))))

theorem targets_poly : ComputableInPolyTime (fun p : ℕ × Site => targets p.1 p.2)
    wallSiteCode nodesCode := by
  have r := fst encNat siteCode
  have a := snd encNat siteCode
  exact choose_poly.comp (a.prod ((positive_poly.comp (r.prod (a.prod (const false)))).prod
    (positive_poly.comp (r.prod (a.prod (const true))))))

theorem flags_poly : ComputableInPolyTime (fun p : ℕ × List Site => flags p.1 p.2)
    (encPair encNat (encList siteCode)) (encPair nodesCode nodesCode) := by
  have sites := snd encNat (encList siteCode)
  have inb := flatMapWith targets_poly (fst encNat (encList siteCode)) sites
  have out := flatMapWith (sources_poly.comp (snd encBool siteCode)) (const false) sites
  exact out.prod inb

end
end Reservations.Paper.Flex.Sign
#print axioms Reservations.Paper.Flex.Sign.flags_poly
