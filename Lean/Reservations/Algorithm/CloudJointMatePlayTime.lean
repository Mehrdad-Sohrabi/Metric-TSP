import CloudJointMatePlay
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A single fold through the switch list. Its growth is bounded by the
total size of the available labels over all compiled jobs. -/

namespace Reservations.Paper.Cable.Mate.Post
open Flex Turing Turing.MultiTapeTM ComputableInPolyTime ChoicesAt
set_option maxHeartbeats 1900000
set_option maxRecDepth 11600

abbrev stageCode := encPair (encPair Due.entryCode Due.pinMenuCode) linksCode
abbrev workCode := encPair (encPair encUnary Due.tableCode) pairRowsCode
abbrev pulseCode := encPair (encPair workCode linksCode) stageCode

def Timed (step : Pulse) := ComputableInPolyTime
    (fun t : (((ℕ × List Due.Entry) × List PairRow) × Rows) × Stage =>
      step t.1.1.1.1 t.1.1.1.2 t.1.1.2 t.1.2 t.2) pulseCode linksCode

def Bounded (step : Pulse) (bank : Stage → Rows) := ∀ n E ord cur s,
  (encList indexCode (step n E ord cur s)).length ≤
    (encList indexCode cur).length + (encList indexCode (bank s)).length

section
attribute [local irreducible] encPair encList encNat encUnary encBool encRat encBits
  slabRows Due.service

theorem job_poly : ComputableInPolyTime
    (fun p : Frame × Due.Entry => job p.1 p.2) slabCode stageCode := by
  have q := fst allCode Due.entryCode
  have a := snd allCode Due.entryCode
  exact (a.prod (Due.service_poly.comp (q.fst'.fst'.fst'.prod a))).prod slabRows_poly

attribute [local irreducible] job

theorem tasks_poly : ComputableInPolyTime tasks allCode (encList stageCode) :=
  mapWith job_poly id' (id' (encIn:=allCode)).fst'.snd'

attribute [local irreducible] tasks

theorem play_poly {step : Pulse} {bank : Stage → Rows} (time : Timed step)
    (small : Bounded step bank) (hb : ComputableInPolyTime bank stageCode linksCode) :
    ComputableInPolyTime (play step) allCode linksCode := by
  have q := id' (encIn:=allCode)
  have p := q.fst'.fst'.fst'
  have par := (p.fst'.fst'.fst'.fst'.fst'.prod p.snd').prod q.snd'
  have growth := ((ComputableInPolyTime.map hb).comp tasks_poly).polyBounded_length
  refine foldlWith_of_bounded_growth
    (step:=fun r : (ℕ × List Due.Entry) × List PairRow => step r.1.1 r.1.2 r.2)
    par tasks_poly q.fst'.fst'.snd' time growth ?_
  intro f cur s hs
  refine (small _ _ _ _ _).trans (Nat.add_le_add_left ?_ _)
  have h := length_encList_sublist linksCode
    (List.singleton_sublist.mpr (List.mem_map_of_mem (f:=bank) hs))
  simp only [encList_cons,List.length_append,length_frame,encList_nil,List.length_nil] at h
  simp only [Function.comp_apply]
  exact le_trans (le_refl (linksCode (bank s)).length)
    (by omega)
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.play_poly
