import CloudKeepRounds
import CloudSideMachine
import CloudFlexMachine
import PaperWall
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The retention sweep with all three wall tests

Each input row includes the cell, its remaining children, the original
direction and split data, the remaining flag and the incoming mass.
A cell can have several rows, e.g. for both choices of an edge incident
to a pole. Each row is tested against the same retained ancestors.
The small inner sets and the live directions are computed inside the
sweep. The additional trace returns the actual witnesses for each row. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

abbrev Card := Node × (Nodes × Flex.Data) × Bool × ℚ
abbrev Cards := List Card
abbrev cardEnc :=
  encPair natEncoding (encPair (encPair toursEncoding Flex.dataEnc) (encPair encBool encRat))
abbrev cardsEnc := encList cardEnc
abbrev checkEnc := encPair probeEnc cardEnc
abbrev pairCheckEnc := encPair probeEnc natEncoding

def visible (n : ℕ) (D : Node) (K : Nodes) : Nodes :=
  D :: K.filter (fun E => within n D E && !(within n E D))

/-- The threshold comparison has already been made by initial retention.
Any off-root cell still in question has positive excess, so testing the
extra wall rules at zero here suffices for every sweep parameter. -/
def prepare (p : Probe) (q : Card) : WallStep :=
  let a := p.1
  let n := Prim.cities (normalize a.1.1.1)
  let D := q.1
  let K := visible n D p.2
  let Q := SmallCut.smallSides n a.2 D a.1.2
  let tables := Flex.tables n K D q.2.1.2
  ((((a,K),D),q.2.1.1,Q),tables,q.2.2.1,q.2.2.2,0)

def succeeds (p : Probe) (q : Card) :=
  decide (border (p.1.1.1.1,p.1.1.2) q.1 ≤ 4) && ((wallStep (prepare p q)).1.2 != 0)

def matchesCell (p : Probe × Node) (q : Card) :=
  let n := Prim.cities (normalize p.1.1.1.1.1)
  within n p.2 q.1 && (within n q.1 p.2 && succeeds p.1 q)

def testCards : Test Cards :=
  fun p => existsHit p.1.1 (matchesCell (p.1.2,p.2))

def run := complete testCards

def report (p : Cards × SweepRoot) (row : ℚ × Nodes) :=
  (row,p.1.map fun q => wallStep (prepare (p.2,row.2) q))

def trace (p : Cards × SweepRoot) := (run p).map (report p)

abbrev sweepRowEnc := encPair encRat toursEncoding
abbrev reportEnc := encPair sweepRowEnc (encList resultWallEnc)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair within
  SmallCut.smallSides Flex.tables border wallStep normalize Prim.cities

theorem visible_poly :
    ComputableInPolyTime (fun p : (ℕ × Node) × Nodes => visible p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary natEncoding) toursEncoding) toursEncoding := by
  let e := encPair encUnary natEncoding
  have hp := fst e natEncoding
  have hd := snd e natEncoding
  have up := within_poly.comp (hp.fst'.prod (hp.snd'.prod hd))
  have down := within_poly.comp (hp.fst'.prod (hd.prod hp.snd'))
  have k := fst e toursEncoding
  have l := filterWith (bool_and' up (bool_not.comp down)) k (snd e toursEncoding)
  exact (ComputableInPolyTime.cons natEncoding).comp (k.snd'.prod l)

attribute [local irreducible] visible

theorem prepare_poly :
    ComputableInPolyTime (fun p : Probe × Card => prepare p.1 p.2) checkEnc stepEnc := by
  have hp := fst probeEnc cardEnc
  have hq := snd probeEnc cardEnc
  have a := hp.fst'
  have n := Prim.cities_poly.comp (normalize_poly.comp a.fst'.fst'.fst')
  have k := visible_poly.comp ((n.prod hq.fst').prod hp.snd')
  have Q := SmallCut.smallSides_poly.comp
    ((n.prod a.snd').prod (hq.fst'.prod a.fst'.snd'))
  have tab := Flex.tables_poly.comp (((n.prod k).prod hq.fst').prod hq.snd'.fst'.snd')
  have sit := ((a.prod k).prod hq.fst').prod (hq.snd'.fst'.fst'.prod Q)
  exact sit.prod (tab.prod (hq.snd'.snd'.fst'.prod (hq.snd'.snd'.snd'.prod (const 0))))

attribute [local irreducible] prepare

theorem succeeds_poly :
    ComputableInPolyTime (fun p : Probe × Card => succeeds p.1 p.2) checkEnc encBool := by
  have a := (fst probeEnc cardEnc).fst'.fst'
  have q := snd probeEnc cardEnc
  have cut := border_poly.comp ((a.fst'.fst'.prod a.snd').prod q.fst')
  have ans := (wallStep_poly.comp prepare_poly).fst'.snd'
  exact bool_and' (rat_le' cut (const 4)) (ans.bne (const 0))

attribute [local irreducible] succeeds

theorem matchesCell_poly :
    ComputableInPolyTime (fun p : (Probe × Node) × Card => matchesCell p.1 p.2)
      (encPair pairCheckEnc cardEnc) encBool := by
  have hp := fst pairCheckEnc cardEnc
  have q := snd pairCheckEnc cardEnc
  have n := Prim.cities_poly.comp (normalize_poly.comp hp.fst'.fst'.fst'.fst'.fst')
  have h1 := within_poly.comp (n.prod (hp.snd'.prod q.fst'))
  have h2 := within_poly.comp (n.prod (q.fst'.prod hp.snd'))
  exact bool_and' h1 (bool_and' h2 (succeeds_poly.comp (hp.fst'.prod q)))

attribute [local irreducible] matchesCell

theorem testCards_poly : ComputableInPolyTime testCards (testEnc cardsEnc) encBool := by
  have p := fst (encPair cardsEnc probeEnc) natEncoding
  have d := snd (encPair cardsEnc probeEnc) natEncoding
  exact hit_poly matchesCell_poly (p.snd'.prod d) p.fst'

theorem run_poly : ComputableInPolyTime run (ctxEnc cardsEnc) agendaEnc :=
  complete_poly testCards_poly

theorem run_machine : Machine (ctxEnc cardsEnc) agendaEnc run := compile run_poly

theorem report_poly :
    ComputableInPolyTime (fun p : (Cards × SweepRoot) × ℚ × Nodes => report p.1 p.2)
      (encPair (ctxEnc cardsEnc) sweepRowEnc) reportEnc := by
  have p := fst (ctxEnc cardsEnc) sweepRowEnc
  have row := snd (ctxEnc cardsEnc) sweepRowEnc
  exact row.prod (mapWith (wallStep_poly.comp prepare_poly) (p.snd'.prod row.snd') p.fst')

attribute [local irreducible] report run

theorem trace_poly :
    ComputableInPolyTime trace (ctxEnc cardsEnc) (encList reportEnc) := by
  unfold trace
  exact mapWith report_poly id' run_poly

theorem trace_machine : Machine (ctxEnc cardsEnc) (encList reportEnc) trace :=
  compile trace_poly

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.run_machine
#print axioms Reservations.Paper.Keep.trace_machine
