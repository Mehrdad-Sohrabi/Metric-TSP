import CloudSecondCompact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Enumerating all bounded-width observations and evaluating them
on each candidate seed takes polynomial time for fixed limits. -/
namespace Reservations.Paper.Fair.Search.Select
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option maxHeartbeats 2100000
set_option maxRecDepth 11200

abbrev tagEnc := encPair encBool encBool
abbrev literalEnc := encPair tagEnc (encPair nodeCode keyEnc)
abbrev signedEnc := encPair literalEnc encBool
abbrev columnEnc := encList signedEnc
abbrev matrixEnc := encList columnEnc
abbrev poolEnc := encList seedMassEnc
abbrev baseEnc := encPair bookEnc reductionEnc
abbrev scanEnc := encPair baseEnc seedEnc
abbrev contextEnc := encPair baseEnc matrixEnc

section
attribute [local irreducible] encBool encUnary encNat encRat encList encPair
    combinations forms eval lanes divides assemble selectiveRun

theorem probes_poly (d : ℕ) :
    ComputableInPolyTime (fun p => probes p d) bookEnc (encList literalEnc) := by
  have p := id' (encIn:=bookEnc)
  have xs := (combinations_poly d).comp (p.fst'.fst'.prod forms_poly)
  have a := (snd encBool nodeCode).prod (const (encOut:=keyEnc) (0,false))
  have x := (const (encOut:=tagEnc) (false,false)).prod a
  have y := (const (encOut:=tagEnc) (false,true)).prod a
  have pair := (cons literalEnc).comp (x.prod ((cons literalEnc).comp (y.prod (const []))))
  have b := (snd encBool ownEnc).fst'.fst'
  have r := (const (encOut:=nodeCode) []).prod (b.prod (const (encOut:=encBool) false))
  have t := (const (encOut:=nodeCode) []).prod (b.prod (const (encOut:=encBool) true))
  have u := (const (encOut:=tagEnc) (true,false)).prod r
  have v := (const (encOut:=tagEnc) (true,true)).prod r
  have w := (const (encOut:=tagEnc) (true,true)).prod t
  have last := (cons literalEnc).comp (w.prod (const []))
  have trip := (cons literalEnc).comp (u.prod ((cons literalEnc).comp (v.prod last)))
  exact (listAppend literalEnc).comp ((flatMapWith pair (const true) xs).prod
    (flatMapWith trip (const true) p.snd'.fst'.snd'))

attribute [local irreducible] probes

theorem extendColumn_poly :
    ComputableInPolyTime (fun t : Probe × Column => extendColumn t.1 t.2)
      (encPair literalEnc columnEnc) matrixEnc := by
  have z := fst literalEnc columnEnc
  have q := snd literalEnc columnEnc
  have a := fun b => (cons signedEnc).comp ((z.prod (const b)).prod q)
  exact (cons columnEnc).comp ((a false).prod ((cons columnEnc).comp ((a true).prod (const []))))

attribute [local irreducible] extendColumn

theorem columns_poly (n : ℕ) :
    ComputableInPolyTime (fun L => columns L n) (encList literalEnc) matrixEnc := by
  induction n with
  | zero => exact const [[]]
  | succ n ih =>
    have a := flatMapWith extendColumn_poly (snd (encList literalEnc) literalEnc)
      (ih.comp (fst (encList literalEnc) literalEnc))
    exact (cons columnEnc).comp ((const []).prod (flatMapWith a id' id'))

attribute [local irreducible] columns

theorem catalog_poly : ComputableInPolyTime catalog bookEnc matrixEnc :=
  (columns_poly lengthLimit).comp (probes_poly widthLimit)

theorem observe_poly :
    ComputableInPolyTime (fun t : ((Book × Reduction) × Seed) × Probe =>
      observe t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair scanEnc literalEnc) encBool := by
  have x := fst scanEnc literalEnc
  have z := snd scanEnc literalEnc
  have p := x.fst'.fst'
  have n := p.fst'.fst'
  have s := x.snd'
  have q := assemble_poly.comp (x.fst'.prod s.fst')
  have a := selectiveRun_time q p s.snd'.fst' s.snd'.snd' n
  have v := divides_poly.comp ((n.prod (lanes_poly.comp (p.prod a))).prod z.snd'.fst')
  have e := eval_poly.comp ((n.prod s.snd'.fst').prod z.snd'.fst')
  have k := z.snd'.snd'
  exact ComputableInPolyTime.ite z.fst'.fst' (ComputableInPolyTime.ite z.fst'.snd'
    (contains s.fst' k) (contains s.snd'.snd' k.fst')) (ComputableInPolyTime.ite z.fst'.snd' v e)

attribute [local irreducible] observe

theorem entry_poly :
    ComputableInPolyTime (fun t : ((Book × Reduction) × Seed) × Column =>
      entry t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair scanEnc columnEnc) encBool := by
  have z := snd scanEnc signedEnc
  have a := observe_poly.comp ((fst scanEnc signedEnc).prod z.fst')
  exact allWith (beq a z.snd') (fst scanEnc columnEnc) (snd scanEnc columnEnc)

attribute [local irreducible] entry

theorem tagSeed_poly :
    ComputableInPolyTime (fun t : ((Book × Reduction) × Matrix) × SeedMass =>
      tagSeed t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair contextEnc seedMassEnc) taggedSeedEnc := by
  have s := snd contextEnc seedMassEnc
  have x := fst contextEnc seedMassEnc
  exact s.prod (mapWith entry_poly (x.fst'.prod s.fst') x.snd')

attribute [local irreducible] tagSeed

theorem compress_poly {f : Compression} (hf : CompressionPoly f) :
    ComputableInPolyTime (fun t : ((Book × Reduction) × Matrix) × Pool =>
      compress f t.1.1.1 t.1.1.2 t.1.2 t.2) (encPair contextEnc poolEnc) poolEnc := by
  have x := fst contextEnc poolEnc
  exact hf.comp (((length_list columnEnc).comp x.snd').prod
    (mapWith tagSeed_poly x (snd contextEnc poolEnc)))

end
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.catalog_poly
#print axioms Reservations.Paper.Fair.Search.Select.compress_poly
