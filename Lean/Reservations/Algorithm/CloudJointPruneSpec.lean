import CloudJointPrune
import CloudJointMarkSwitch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The marker starts from the original paid tree -/
noncomputable section
namespace Reservations.Paper.Cable.MarkerBuild
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Flex
set_option maxHeartbeats 1290000
set_option maxRecDepth 10800

variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Selection W} {code : ℤ ↪ ℕ} {C : Context}
  {p : Fin B.sites.card → Event} {old : Fin L.m → Past}
  {t : Rows} {past : List Past} {events : List Event}

theorem all_listed {α : Type} {k : ℕ} {rows : Fin m → α} {l : List α}
    {f : Fin m → Label k} (eq : l = (List.finRange m).map rows)
    (get : α → Index) (ok : ∀ j, Names (f j) (get (rows j))) :
    Copies (copies univ f) (l.map get) := by
  simpa using listed (S:=univ) eq (fun _ => true) get (by simp) ok

theorem base_spec (tree : Copies T.val t)
    (entries : events = (List.finRange B.sites.card).map p)
    (removed : ∀ j, Names (B.displaced j) (p j).2.1)
    (previous : past = (List.finRange L.m).map old)
    (mates : ∀ i, Names (W.plan.a i) (old i).2.1)
    (links : ∀ i, Names (W.plan.b i) (old i).2.2) :
    Copies B.primary (base t past events) := by
  have a := all_listed previous (·.2.1) mates
  have b := all_listed previous (·.2.2) links
  have e := all_listed entries (·.2.1) removed
  apply tree.prune ((a.append b).append e)
  rw [← W.full,Incidence.Plan.full,B.split]
  ac_rfl
end Reservations.Paper.Cable.MarkerBuild
#print axioms Reservations.Paper.Cable.MarkerBuild.base_spec
