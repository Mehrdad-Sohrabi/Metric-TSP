import CloudKeepWall
import CloudFlexPoleTime
import Shift.MarkTime
import Shift.Events
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Assembling wall inputs from one hierarchy

For each cell the supplied data are the original oriented child tree,
the landing signals and the original incoming amount. The removals come
from the schedule history. The machine computes the remaining children,
the poles, the permitted initial edges on their path, and all splits. -/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

abbrev Entry := Node × Flex.Tree × List Flex.Signal × ℚ
abbrev Register := List Entry
abbrev entryEnc := encPair natEncoding
  (encPair Flex.treeCode (encPair Flex.signalsEnc encRat))
abbrev registerEnc := encList entryEnc
abbrev ctxInput := Raw × Nodes
abbrev inputStepEnc := encPair suppliedEncoding toursEncoding
abbrev fullInput := (Register × Layout) × SweepRoot
abbrev fullInputEnc := encPair (encPair registerEnc layoutEnc) sweepRootEnc

def endpoints (e : Event) : Nodes := [e.2.2.1.1,e.2.2.1.2]
def removed (H : Layout) : Nodes := (historyRows H).flatMap endpoints

def stays (n : ℕ) (A : Nodes) (D : Node) : Bool :=
  !(existsHit A (Flex.equalCity n D))

def survivors (n : ℕ) (A : Nodes) (H : Flex.Tree) : Nodes :=
  H.1.filter (stays n A)

def expand (p : ctxInput) (e : Entry) : Cards :=
  let n := Prim.cities (normalize p.1.1)
  let D := e.1
  let V := survivors n p.2 e.2.1
  let L := largeList ((p.1,D),V)
  let X := Flex.bundle n e.2.1 L e.2.2.1
  X.map fun f => (D,(V,f),stays n p.2 D,e.2.2.2)

def deck (p : fullInput) : Cards :=
  p.1.1.flatMap (expand ((p.2.1.1.1,p.2.1.2),removed p.1.2))

def solve (p : fullInput) := run (deck p,p.2)

def detailed (p : fullInput) := (deck p,trace (deck p,p.2))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair Flex.equalCity
  historyRows largeList Prim.cities normalize Flex.bundle run trace

theorem endpoints_poly : ComputableInPolyTime endpoints eventEnc toursEncoding := by
  have i : ComputableInPolyTime (fun e : Event => e) eventEnc eventEnc := id'
  have p := i.snd'.snd'.fst'
  have cons := ComputableInPolyTime.cons natEncoding
  exact cons.comp (p.fst'.prod (cons.comp (p.snd'.prod (const []))))

theorem removed_poly : ComputableInPolyTime removed layoutEnc toursEncoding :=
  (ComputableInPolyTime.flatten natEncoding).comp
    ((ComputableInPolyTime.map endpoints_poly).comp historyRows_poly)

theorem stays_poly :
    ComputableInPolyTime (fun p : (ℕ × Nodes) × Node => stays p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary toursEncoding) natEncoding) encBool := by
  have p := fst (encPair encUnary toursEncoding) natEncoding
  have q := snd (encPair encUnary toursEncoding) natEncoding
  exact bool_not.comp (hit_poly Flex.equalCity_poly (p.fst'.prod q) p.snd')

attribute [local irreducible] stays removed

theorem survivors_poly :
    ComputableInPolyTime (fun p : (ℕ × Nodes) × Flex.Tree => survivors p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary toursEncoding) Flex.treeCode) toursEncoding :=
  filterWith stays_poly (fst (encPair encUnary toursEncoding) Flex.treeCode)
    (snd (encPair encUnary toursEncoding) Flex.treeCode).fst'

attribute [local irreducible] survivors

theorem expand_poly :
    ComputableInPolyTime (fun p : ctxInput × Entry => expand p.1 p.2)
      (encPair inputStepEnc entryEnc) cardsEnc := by
  have p := fst inputStepEnc entryEnc
  have e := snd inputStepEnc entryEnc
  have n := Prim.cities_poly.comp (normalize_poly.comp p.fst'.fst')
  have A := n.prod p.snd'
  have V := survivors_poly.comp (A.prod e.snd'.fst')
  have L := largeList_poly.comp ((p.fst'.prod e.fst').prod V)
  have X := Flex.bundle_poly.comp (((n.prod e.snd'.fst').prod L).prod e.snd'.snd'.fst')
  have flag := stays_poly.comp (A.prod e.fst')
  let tag := encPair (encPair natEncoding toursEncoding) (encPair encBool encRat)
  have a := fst tag Flex.dataEnc
  have b := snd tag Flex.dataEnc
  exact mapWith (a.fst'.fst'.prod ((a.fst'.snd'.prod b).prod a.snd'))
    ((e.fst'.prod V).prod (flag.prod e.snd'.snd'.snd')) X

attribute [local irreducible] expand

theorem deck_poly : ComputableInPolyTime deck fullInputEnc cardsEnc := by
  have p := fst (encPair registerEnc layoutEnc) sweepRootEnc
  have a := (snd (encPair registerEnc layoutEnc) sweepRootEnc).fst'
  exact flatMapWith expand_poly ((a.fst'.fst'.prod a.snd').prod (removed_poly.comp p.snd')) p.fst'

theorem solve_poly : ComputableInPolyTime solve fullInputEnc agendaEnc :=
  run_poly.comp (deck_poly.prod (snd (encPair registerEnc layoutEnc) sweepRootEnc))

theorem solve_machine : Machine fullInputEnc agendaEnc solve := compile solve_poly

theorem detailed_poly :
    ComputableInPolyTime detailed fullInputEnc (encPair cardsEnc (encList reportEnc)) :=
  deck_poly.prod (trace_poly.comp (deck_poly.prod (snd (encPair registerEnc layoutEnc) sweepRootEnc)))

theorem detailed_machine : Machine fullInputEnc (encPair cardsEnc (encList reportEnc)) detailed :=
  compile detailed_poly

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.solve_machine
#print axioms Reservations.Paper.Keep.detailed_machine
