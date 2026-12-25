import CloudExteriorPaint
import CloudFlexTreeTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code.Paint
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 970000
set_option maxRecDepth 6800

variable {α : Type} {e : α ↪ List Bool} {bad : ℕ → α → α → Bool}
    (test : ComputableInPolyTime (fun p : (ℕ × α) × α => bad p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary e) e) encBool)

abbrev data (e : α ↪ List Bool) := encPair encUnary (encList e)
abbrev board (e : α ↪ List Bool) := encPair (encList e) (encPair (encList e) (encList e))
abbrev step (e : α ↪ List Bool) := encPair (data e) (board e)

attribute [local irreducible] encList encPair encBool encUnary
include test

theorem free_time :
    ComputableInPolyTime (fun p : (ℕ × List α) × α => free (bad p.1.1) p.1.2 p.2)
      (encPair (data e) e) encBool := by
  have p := fst (data e) e
  exact (listIsEmpty' e).comp (filterWith test (p.fst'.prod (snd (data e) e)) p.snd')

attribute [local irreducible] free
theorem pass_time :
    ComputableInPolyTime (fun p : (ℕ × List α) × Board α => pass (bad p.1.1) p.1.2 p.2)
      (step e) (board e) := by
  have q := fst (step e) e
  have a := snd (step e) e
  have u := (free_time test).comp ((q.fst'.fst'.prod q.snd'.fst').prod a)
  have v := (free_time test).comp ((q.fst'.fst'.prod q.snd'.snd'.fst').prod a)
  have L := (fst (data e) (board e)).snd'
  exact (filterWith u id' L).prod ((filterWith (bool_and' (bool_not.comp u) v) id' L).prod
    (filterWith (bool_and' (bool_not.comp u) (bool_not.comp v)) id' L))

theorem paint_time :
    ComputableInPolyTime (fun p : ℕ × List α => paint (bad p.1) p.2 (p.1+1))
      (data e) (board e) := by
  have L := snd encUnary (encList e)
  have init := L.prod ((const (encOut:=encList e) []).prod (const (encOut:=encList e) []))
  refine iterateWithInput_of_bounded_growth (step:=fun p : ℕ × List α => pass (bad p.1) p.2)
    (unary_add' (fst encUnary (encList e)) (const 1)) init (pass_time test)
    (growth:=fun p => (board e (p.2,p.2,p.2)).length)
    ⟨(L.prod (L.prod L)).polyBounded_length,fun p B => ?_⟩
  refine (le_trans ?_ (Nat.le_add_left _ _))
  have lower (f : α → Bool) : (encList e (p.2.filter f)).length ≤ (encList e p.2).length :=
    length_encList_sublist e List.filter_sublist
  have h₀ := lower (free (bad p.1) B.1)
  have h₁ := lower (fun x => !free (bad p.1) B.1 x && free (bad p.1) B.2.1 x)
  have h₂ := lower (fun x => !free (bad p.1) B.1 x && !free (bad p.1) B.2.1 x)
  simp only [board,pass,length_encPair]
  omega

attribute [local irreducible] paint
theorem groups_time :
    ComputableInPolyTime (fun p : ℕ × List α => groups (paint (bad p.1) p.2 (p.1+1)))
      (data e) (encList (encList e)) := by
  have h := paint_time test
  have last := (cons (encList e)).comp (h.snd'.snd'.prod (const []))
  exact (cons (encList e)).comp (h.fst'.prod
    ((cons (encList e)).comp (h.snd'.fst'.prod last)))

end Reservations.Exterior.Code.Paint
#print axioms Reservations.Exterior.Code.Paint.groups_time
