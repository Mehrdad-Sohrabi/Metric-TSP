import Reservations.PairOrder

/-! The machine supplies a full schedule, whose ties may differ from
those of the existential construction. A provider can realize any one
such input without changing the ambient instance or the local definitions. -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical
set_option linter.concreteInstances false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

structure Input where
  n : ℕ
  c : Vec n
  x : Vec n
  d : Bands c x
  hx : x ∈ subtourLP n

def Input.Full (a : Input) := {L : a.d.Schedules a.hx // ∀ R, (L.localPlan R).Full}

class Provider where
  schedule : (a : Input) → a.Full

variable {n : ℕ} {c x : Vec n}

def provided [P : Provider] (d : Bands c x) (hx : x ∈ subtourLP n) : d.Schedules hx :=
  (P.schedule ⟨n,c,x,d,hx⟩).val

theorem provided_full [P : Provider] (d : Bands c x) (hx : x ∈ subtourLP n) (R : d.Region) :
    ((provided d hx).localPlan R).Full := (P.schedule ⟨n,c,x,d,hx⟩).property R

def fallback : Provider :=
  ⟨fun a => ⟨make a.d a.hx,make_full a.d a.hx⟩⟩

variable {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx)

def supplying (full : ∀ R, (L.localPlan R).Full) : Provider :=
  ⟨Function.update fallback.schedule (⟨n,c,x,d,hx⟩ : Input) ⟨L,full⟩⟩

theorem supplied_eq (full : ∀ R, (L.localPlan R).Full) :
    @provided n c x (supplying L full) d hx = L := by
  let a : Input := ⟨n,c,x,d,hx⟩
  let v : a.Full := ⟨L, full⟩
  have e : Function.update fallback.schedule a v a = v := Function.update_self ..
  exact congrArg (fun k : a.Full => k.val) e

theorem use_supplied (full : ∀ R, (L.localPlan R).Full)
    {P : d.Schedules hx → Prop}
    (proof : ∀ [_choice : Provider], P (provided d hx)) : P L := by
  rw [← supplied_eq L full]
  exact @proof (supplying L full)

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.use_supplied
