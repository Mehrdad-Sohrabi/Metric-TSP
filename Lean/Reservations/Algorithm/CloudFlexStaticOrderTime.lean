import CloudFlexStaticOrder
import CloudFlexStaticRankTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Sorting the scheduled sheets in polynomial time -/
namespace Reservations.Paper.Cable.OldRows
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
abbrev assignCode := encPair sourcesCode sourceCode
abbrev sheetsCode := encList sheetCode
abbrev unsortedCode := encPair fullCode (encPair nodeCode sourcesCode)

section
attribute [local irreducible] encPair encNat encRat encList encUnary encBool priorSite sheet

theorem lowerLevel_poly : ComputableInPolyTime
    (fun p : Source × Source => lowerLevel p.1 p.2) (encPair sourceCode sourceCode) encBool :=
  rat_lt' (snd sourceCode sourceCode).fst'.fst'.snd' (fst sourceCode sourceCode).fst'.fst'.snd'

theorem before_poly : ComputableInPolyTime
    (fun p : Source × Source => before p.1 p.2) (encPair sourceCode sourceCode) encBool :=
  priorSite_poly.comp ((snd sourceCode sourceCode).prod (fst sourceCode sourceCode))

theorem position_poly : ComputableInPolyTime
    (fun p : List Source × Source => position p.1 p.2) assignCode encNat :=
  unary_to_binary.comp ((length_list sourceCode).comp
    (filterWith before_poly (snd sourcesCode sourceCode) (fst sourcesCode sourceCode)))

theorem level_poly : ComputableInPolyTime
    (fun p : List Source × Source => level p.1 p.2) assignCode encNat :=
  unary_to_binary.comp ((length_list sourceCode).comp
    (filterWith lowerLevel_poly (snd sourcesCode sourceCode) (fst sourcesCode sourceCode)))

attribute [local irreducible] position level

theorem fill_poly : ComputableInPolyTime
    (fun p : List Source × Source => fill p.1 p.2) assignCode sheetCode := by
  have x := snd sourcesCode sourceCode
  exact sheet_poly.comp (x.fst'.prod ((position_poly.prod level_poly).prod x.snd'))

theorem atRank_poly : ComputableInPolyTime
    (fun p : ℕ × Sheet => atRank p.1 p.2) (encPair encNat sheetCode) encBool :=
  decide_eq' (snd encNat sheetCode).fst'.fst'.fst'.fst' (fst encNat sheetCode)

theorem findSheet_poly : ComputableInPolyTime
    (fun p : List Sheet × ℕ => findSheet p.1 p.2) (encPair sheetsCode encNat) sheetCode := by
  have a := filterWith atRank_poly (snd sheetsCode encNat) (fst sheetsCode encNat)
  exact listGetD_binary (encA:=sheetCode) default a (const 0)

attribute [local irreducible] fill findSheet book

theorem sorted_poly : ComputableInPolyTime sorted sourcesCode sheetsCode :=
  mapWith findSheet_poly (mapWith fill_poly id' id') (binary_range.comp (length_list sourceCode))

theorem sequence_poly : ComputableInPolyTime sequence sourcesCode samplesCode :=
  (ComputableInPolyTime.map (fst sampleCode nodesCode)).comp sorted_poly

theorem prepare_poly : ComputableInPolyTime
    (fun p : Vectors × City × List Source => prepare p.1 p.2.1 p.2.2)
    unsortedCode ruleCode := by
  have a := snd fullCode (encPair nodeCode sourcesCode)
  have b := fst fullCode (encPair nodeCode sourcesCode)
  exact book_poly.comp (b.prod (a.fst'.prod (sequence_poly.comp a.snd')))

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.prepare_poly
#print axioms Reservations.Paper.Cable.OldRows.sorted_poly

