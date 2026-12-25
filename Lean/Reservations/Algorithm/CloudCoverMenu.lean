import CloudCoverEdgesTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The signed selector consumes the normalized rational metric
and a grouped display. Its outputs are tested independently. A
downstream tournament can ignore unsuccessful attempts. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex
set_option maxHeartbeats 1450000
set_option maxRecDepth 8100

abbrev Signer := MatrixInput × Grouped → List Decisions
abbrev signEnc := encPair pricesEnc groupedEnc
abbrev menuEnc := encPair pricesEnc (encList groupedEnc)
abbrev SignPoly (sign : Signer) := ComputableInPolyTime sign signEnc (encList decisionsEnc)

def tourAttempts (sign : Signer) (q : MatrixInput × Grouped) :=
  (sign q).map (fun x => repairTour (q.1.1,q.2,x))

def trySigns (sign : Signer) (q : MatrixInput × List Grouped) :=
  q.2.flatMap (fun u => tourAttempts sign (q.1,u))

section
attribute [local irreducible] encUnary encRat encNat encIntBin encList encPair MetricTSP.eulerShortcut
  repairTour

theorem tourAttempts_poly {sign : Signer} (hs : SignPoly sign)
    (time : ComputableInPolyTime (fun q : ℕ × Cable.Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary linksCode) nodeCode) :
    ComputableInPolyTime (tourAttempts sign) signEnc nodesCode := by
  have p := fst signEnc decisionsEnc
  have x := snd signEnc decisionsEnc
  have v := (repairTour_time time).comp (p.fst'.fst'.prod (p.snd'.prod x))
  exact mapWith v id' hs

attribute [local irreducible] tourAttempts

theorem trySigns_poly {sign : Signer} (hs : SignPoly sign)
    (time : ComputableInPolyTime (fun q : ℕ × Cable.Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary linksCode) nodeCode) :
    ComputableInPolyTime (trySigns sign) menuEnc nodesCode :=
  flatMapWith (tourAttempts_poly hs time)
    (fst pricesEnc (encList groupedEnc)) (snd pricesEnc (encList groupedEnc))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.trySigns_poly
