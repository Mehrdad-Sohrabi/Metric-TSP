import CloudFlexXLow
import CloudFlexHighTime
import CloudFlexWalkRecordsTime
import CloudFlexWalkGuardTime
import Reservations.SiteAssignedPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two assignment flags at a low site -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price Assembly
open Bands Bands.Schedules Flex Flex.Measure SmallCut
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9600

def twin (G : List Evaluation) (g : Evaluation) :=
  let K := activeAt (locations G) g
  picks g K g.2.1.1.1 && picks g K g.2.1.1.2

noncomputable section
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {G : List Evaluation}

theorem twin_iff (h : Snapshot L i g) (hs : Summaries L G) (own : FirstOwner L)
    (hz : (L.trial i).z < (Column.k0:ℝ)) :
    twin G g = true ↔ smallAssigned L i = true ∧ largeAssigned L i = true := by
  have recs := h.activeAt hs
  simp only [twin,Bool.and_eq_true,h.picks_iff recs own hz,h.atStep.first,h.atStep.second,
    smallAssigned,largeAssigned,Region.Schedule.hasLow,decide_eq_true_eq]
  unfold smallerEnd largerEnd
  split
  · exact Iff.rfl
  exact and_comm
end
section
open Turing Turing.MultiTapeTM ComputableInPolyTime
attribute [local irreducible] encNat encRat encUnary encPair encList canAssign highTarget
abbrev sourceCode := encPair sourceTestCode nodeCode

theorem own_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => owner p.1.1 p.1.2 p.2)
      sourceCode nodeCode := by
  have b := fst sourceTestCode nodeCode
  have a := b.fst'.snd'.fst'.fst'
  have v := snd sourceTestCode nodeCode
  have ok := canAssign_poly.comp (b.prod (a.fst'.prod v))
  exact ComputableInPolyTime.ite ok a.fst' a.snd'

attribute [local irreducible] Flex.Measure.owner

theorem picked_poly :
    ComputableInPolyTime (fun p : (Evaluation × Cells) × Cell => picks p.1.1 p.1.2 p.2)
      sourceCode encBool := by
  have h := fst sourceCode nodeCode
  have v := snd sourceCode nodeCode
  have a := h.fst'.prod v
  have n := h.fst'.fst'.fst'.fst'.fst'
  have eq := equalCity_poly.comp ((n.prod (own_poly.comp a)).prod h.snd')
  exact seesWith (bool_and' (highTarget_poly.comp a) eq) id'
    (fst sourceTestCode nodeCode).snd'

attribute [local irreducible] picks activeAt

theorem twin_poly :
    ComputableInPolyTime (fun p : List Evaluation × Evaluation => twin p.1 p.2)
      (encPair (encList evaluationCode) evaluationCode) encBool := by
  have g := snd (encList evaluationCode) evaluationCode
  have z := locations_poly.comp (fst (encList evaluationCode) evaluationCode)
  have q := g.prod (activeAt_poly.comp (z.prod g))
  have a := g.snd'.fst'.fst'
  exact bool_and' (picked_poly.comp (q.prod a.fst')) (picked_poly.comp (q.prod a.snd'))
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.twin_iff
#print axioms Reservations.Paper.Due.twin_poly
