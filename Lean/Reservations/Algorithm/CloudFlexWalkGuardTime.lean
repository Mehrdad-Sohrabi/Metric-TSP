import CloudFlexWalkGuard
import CloudFlexWalkTime
import CloudFlexRiseTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Polynomial checks of an anchor's required paths -/
namespace Reservations.Paper.Flex.Measure
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1700000
set_option maxRecDepth 8800

abbrev checkCode := encPair (encPair entriesCode nodesCode) sidesCode

section
attribute [local irreducible] encNat encRat encUnary encList encPair adjacent listedIn equalCity access

theorem seesWith {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {u : α → β} {K : α → List γ} {f : β × γ → Bool}
    (hf : ComputableInPolyTime f (encPair encB encC) encBool)
    (hu : ComputableInPolyTime u encA encB) (hK : ComputableInPolyTime K encA (encList encC)) :
    ComputableInPolyTime (fun x => sees (K x) (fun y => f (u x,y))) encA encBool :=
  bool_not.comp ((listIsEmpty' encC).comp (filterWith hf hu hK))

theorem avoids_poly :
    ComputableInPolyTime (fun p : (ℕ × Cell) × Cells => avoids p.1.1 p.1.2 p.2)
      (encPair inclusionCode nodesCode) nodesCode :=
  filterWith (bool_not.comp equalCity_poly) (fst inclusionCode nodesCode) (snd inclusionCode nodesCode)

theorem blocked_poly :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cell) × Cell => blocked p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair hereCode nodeCode) encBool := by
  have p := fst hereCode nodeCode
  have v := p.fst'.fst'
  have b := snd hereCode nodeCode
  have adj := adjacent_poly.comp (v.prod (p.snd'.prod b))
  have seen := listedIn_poly.comp ((v.fst'.fst'.prod p.fst'.snd').prod b)
  exact bool_and' adj (bool_not.comp seen)

attribute [local irreducible] blocked avoids

theorem protectedAt_poly :
    ComputableInPolyTime (fun p : ((Rate × Cells) × Cells) × Arc =>
      protectedAt p.1.1.1 p.1.1.2 p.1.2 p.2) checkCode encBool := by
  have h := fst (encPair entriesCode nodesCode) sidesCode
  have a := snd (encPair entriesCode nodesCode) sidesCode
  have v := h.fst'.fst'
  have K := avoids_poly.comp ((v.fst'.fst'.prod a.fst').prod h.fst'.snd')
  have S := access_poly.comp ((v.prod K).prod a.snd')
  exact bool_not.comp (seesWith blocked_poly ((v.prod S).prod a.fst') h.snd')

attribute [local irreducible] protectedAt liveAt

theorem safeStep_poly :
    ComputableInPolyTime (fun p : (Rate × Arc) × Location => safeStep p.1.1 p.1.2 p.2)
      (encPair arcCode locationCode) encBool := by
  have h := fst arcCode locationCode
  have l := snd arcCode locationCode
  have y := (ComputableInPolyTime.cons nodeCode).comp (l.fst'.snd'.prod (const []))
  have ends := (ComputableInPolyTime.cons nodeCode).comp (l.fst'.fst'.prod y)
  exact protectedAt_poly.comp (((h.fst'.prod (liveAt_poly.comp l)).prod ends).prod h.snd')

end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.safeStep_poly
