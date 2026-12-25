import CloudJointPolicyRecords
import CloudJointDispatch
import Reservations.CloudJointSlots
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Primary and secondary slots from the prescribed machine records -/
noncomputable section
namespace Reservations.Paper.Cable
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized Assembly.Discount.Cutoff
open Market
set_option maxHeartbeats 850000
set_option maxRecDepth 8200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {W : Realized L T}
  {A : Finset (Fin L.m)} {ext : Fin L.m → Label n} {i : Fin L.m}
  {r : Command}

structure CommandFor (W : Realized L T) (A : Finset (Fin L.m))
    (ext : Fin L.m → Label n) (i : Fin L.m) (r : Command) : Prop where
  principal : r.1 = true ↔ L.Principal i
  mate : Names (W.plan.a i) r.2.1.2.1
  primary : L.Principal i → Side (L.U i) r.2.1.1 ∧ Names (W.plan.b i) r.2.1.2.2
  secondary : ¬L.Principal i → Instance L i (quotient L A ext i) r.2.2

theorem command_spec (ok : CommandFor W A ext i r) :
    Side (W.row A ext i).U (command r).1.1 ∧
      Names (W.row A ext i).mate (command r).1.2.1 ∧
      Names (W.row A ext i).link (command r).1.2.2 ∧
      Copies (W.leftover A ext i).val (command r).2 := by
  by_cases main : L.Principal i
  · rw [command,ite_eq_left (ok.principal.mpr main),Realized.row,ite_eq_left main,
      Realized.leftover,ite_eq_left main]
    exact ⟨(ok.primary main).1,ok.mate,(ok.primary main).2,.nil⟩
  obtain ⟨_,sale⟩ := policy_from_vectors W A ext i _ (ok.secondary main)
  rw [command,ite_eq_right (mt ok.principal.mp main),Realized.row,ite_eq_right main,
    Realized.leftover,ite_eq_right main]
  refine ⟨?_,?_,sale.link,sale.extras⟩
  · change Side _ (unmask (orderFrom r.2.2).1)
    rw [sale.first]
    exact unmask_spec _
  rw [sale.mate]
  exact ok.mate

end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.command_spec
