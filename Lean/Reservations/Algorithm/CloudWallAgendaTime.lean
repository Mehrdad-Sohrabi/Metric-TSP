import CloudWallAgenda
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Polynomial time of ranking and executing the stable piece order. -/
namespace Reservations.Paper.Due
open Flex Flex.Measure Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000

section
attribute [local irreducible] encPair encList encNat encRat encBool encUnary cityMin calls

theorem sooner_poly : ComputableInPolyTime
    (fun p : (ℕ × Entry) × Entry => sooner p.1.1 p.1.2 p.2) sharesCode encBool := by
  have p := id' (encIn:=sharesCode)
  have n := p.fst'.fst'
  have a := p.fst'.snd'
  have b := p.snd'
  have m := cityMin_poly.comp (n.prod b.snd'.fst'.snd')
  have l := cityMin_poly.comp (n.prod a.snd'.fst'.snd')
  have ga := a.fst'.snd'.fst'
  have gb := b.fst'.snd'.fst'
  have pa := a.fst'.fst'.fst'
  have pb := b.fst'.fst'.fst'
  exact bool_or' (rat_lt' pa pb) (bool_and' (decide_eq' pb pa)
    (bool_or' (rat_lt' gb ga) (bool_and' (decide_eq' gb ga) (binary_lt' m l))))

attribute [local irreducible] sooner

theorem slot_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × Entry => slot p.1.1 p.1.2 p.2)
      (encPair batchCode entryCode) encNat := by
  have q := fst batchCode entryCode
  have y := filterWith sooner_poly (q.fst'.prod (snd batchCode entryCode)) q.snd'
  exact unary_to_binary.comp ((length_list entryCode).comp y)

attribute [local irreducible] slot

theorem nth_poly : ComputableInPolyTime
    (fun p : (ℕ × List Entry) × ℕ => nth p.1.1 p.1.2 p.2)
      (encPair batchCode encNat) entryCode := by
  have q := fst (encPair batchCode encNat) entryCode
  have test := decide_eq' (slot_poly.comp (q.fst'.prod (snd (encPair batchCode encNat) entryCode))) q.snd'
  have y := filterWith test id' (fst batchCode encNat).snd'
  exact listGetD_binary (encA:=entryCode) default y (const 0)

attribute [local irreducible] nth

theorem agenda_poly : ComputableInPolyTime
    (fun p : Trial × List Entry => agenda p.1 p.2) bookCode tableCode := by
  have n := (fst trialCode tableCode).fst'.fst'.fst'.fst'
  have xs := binary_range.comp ((length_list entryCode).comp calls_poly)
  exact mapWith nth_poly (n.prod calls_poly) xs
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.agenda_poly
