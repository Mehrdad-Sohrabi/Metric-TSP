import CloudKeepInput
import CloudKeepAssemblyTime
import CloudKeepFlagTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial execution of the wall sweep from the static site data

The remaining inputs in addition to the LP vector and the shifted
metric are the realized schedule history, the chosen unpriced tree
edges and the record of local site tests. The bit selects the routing
convention. The output has one retention list per interval of the
agenda, and the extended version keeps all wall certificates.
-/
namespace Reservations.Paper.Keep
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Laminar
open ComputableInPolyTime
set_option maxHeartbeats 2900000
set_option maxRecDepth 9200

abbrev Batch := (SweepRoot × Layout) × Bool × Flex.Sides × List Flex.Sign.Site
abbrev runEnc := encPair sweepRootEnc layoutEnc
abbrev stationEnc := encPair encBool (encPair Flex.rowsOfSides (encList Flex.Sign.siteCode))
abbrev batchEnc := encPair runEnc stationEnc

def withExtremes (n : ℕ) (X : Nodes) : Nodes :=
  let L := List.range n
  L :: ((L.map fun v => [v]) ++ X)

def prices (p : MatrixInput) := (edgePairs (Prim.cities (normalize p))).map (value p)

def inputs (b : Batch) : Flex.Material :=
  let a := b.1.1
  let p := a.1.1.1
  let n := Prim.cities (normalize p)
  let marks := (removed b.1.2, Flex.Sign.flags a.2 b.2.2.2)
  let x := withExtremes n (cellRows a.1.1)
  ((((n,prices p,a.1.2),a.2),marks,b.2.1),x,regions a.1.1,b.2.2.1)

def configured (b : Batch) : fullInput := ((Flex.assemble (inputs b),b.1.2),b.1.1)
def sweepBatch (b : Batch) := solve (configured b)
def inspectBatch (b : Batch) := detailed (configured b)

section
attribute [local irreducible] encUnary encRat encNat encList encPair regions cellRows normalize
attribute [local irreducible] Flex.assemble Flex.Sign.flags removed solve detailed

theorem withExtremes_poly :
    ComputableInPolyTime (fun p : ℕ × Nodes => withExtremes p.1 p.2)
      (encPair encUnary toursEncoding) toursEncoding := by
  have n := fst encUnary toursEncoding
  have xs := snd encUnary toursEncoding
  have vs := Join.range_poly.comp n
  have leaves := ComputableInPolyTime.map ((cons encNat).comp ((id' (encIn:=encNat)).prod (const [])))
  have all := (listAppend natEncoding).comp ((leaves.comp vs).prod xs)
  exact (cons natEncoding).comp (vs.prod all)

theorem prices_poly : ComputableInPolyTime prices matrixEncoding vectorEncoding :=
  mapWith value_poly id' (Join.labels_poly.comp (Prim.cities_poly.comp normalize_poly))

theorem inputs_poly : ComputableInPolyTime inputs batchEnc Flex.materialCode := by
  have p := fst runEnc stationEnc
  have f := snd runEnc stationEnc
  have a := p.fst'
  have c := a.fst'.fst'.fst'
  have n := Prim.cities_poly.comp (normalize_poly.comp c)
  have v := n.prod ((prices_poly.comp c).prod a.fst'.snd')
  have marked := (removed_poly.comp p.snd').prod (Flex.Sign.flags_poly.comp (a.snd'.prod f.snd'.snd'))
  have whole := withExtremes_poly.comp (n.prod (cellRows_poly.comp a.fst'.fst'))
  exact ((v.prod a.snd').prod (marked.prod f.fst')).prod
    (whole.prod ((regions_poly.comp a.fst'.fst').prod f.snd'.fst'))

attribute [local irreducible] inputs

theorem configured_poly : ComputableInPolyTime configured batchEnc fullInputEnc := by
  have p := fst runEnc stationEnc
  exact ((Flex.assemble_poly.comp inputs_poly).prod p.snd').prod p.fst'

theorem sweepBatch_poly : ComputableInPolyTime sweepBatch batchEnc agendaEnc :=
  solve_poly.comp configured_poly

theorem sweepBatch_machine : Machine batchEnc agendaEnc sweepBatch := compile sweepBatch_poly

theorem inspectBatch_machine : Machine batchEnc (encPair cardsEnc (encList reportEnc)) inspectBatch :=
  compile (detailed_poly.comp configured_poly)
end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.sweepBatch_machine
#print axioms Reservations.Paper.Keep.inspectBatch_machine
