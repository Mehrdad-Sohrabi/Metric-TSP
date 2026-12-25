import CloudCoverFairProfiles
import Reservations.TransferPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Support of donor sources for the actual owner-plan construction.
Each slot needs the local ledger and at most three requests.
Minimizing over a flipped coin preserves its witness set. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9100

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {Z : D.Family} {j : J} {N : ℕ} {f : Draw J A}

theorem Depends.free (h : Depends D N f) (l : J) :
    Depends D N (freeMin l f) := by
  obtain ⟨S,U,sz,v⟩ := h
  refine ⟨S,U,sz,?_⟩
  intro x s y t hs hu
  have hu' (r : J) (hr : r ∈ U) : Selection.flip l s r = Selection.flip l t r := by
    simp only [Selection.flip,hu r hr]
  simp only [freeMin,v x s y t hs hu,v _ _ _ _ hs hu']

variable [Fintype J] {w : Transfer.OwnerPlan Z}
structure NeedsBound (w : Transfer.OwnerPlan Z) (N : ℕ) : Prop where
  zero : ∀ i, Depends D N (w.zeroNeed i)
  one : ∀ i C, Depends D N (w.need i C)

theorem NeedsBound.floor (h : NeedsBound w N) (j : J) (b : Bool) :
    Depends D (3*N+16) (w.floor j b) := by
  have a := (h.zero j).pair ((h.one j false).pair (h.one j true) Prod.mk) Prod.mk
  have t := (item_bound (Z j)).pair (Depends.row D (D.slot j b)) Prod.mk
  refine ((a.pair t Prod.mk).mono (l:=3*N+16) (by omega)).determines ?_
  intro x s y r eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨z,d,e⟩,i,v⟩ := eq
  have hv : x (D.value j b) = y (D.value j b) := v
  have need (C) : w.need j C x s = w.need j C y r := by cases C;exact d;exact e
  simp only [Transfer.OwnerPlan.floor,extendFee,Profile.eligible,Profile.event,hv,z,need,i]
  <;> congr 10 <;> apply Subsingleton.elim

def sourceLimit (N : ℕ) := 3*N+43

theorem NeedsBound.source (h : NeedsBound w N) (l i : J) (b : Bool) :
    Depends D (sourceLimit N) (w.src l i b) := by
  apply Depends.free
  have ledger := (read_bound (Z i)).pair ((first_bound Z (Z i)).pair
    (next_bound Z (Z i)) Prod.mk) Prod.mk
  have a := ledger.pair ((Depends.mark D i).pair (Depends.coin D i) Prod.mk) Prod.mk
  have e := (a.pair (h.floor i b) Prod.mk).pair (symbol_bound D i b) Prod.mk
  refine (e.mono (l:=sourceLimit N) (by unfold sourceLimit;omega)).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨⟨⟨hr,hf,hn⟩,hm,hc⟩,fl⟩,sym⟩ := eq
  simp only [slotSourceF,slotFloorF,booked,Profile.ledger,Profile.item,Profile.addr,
    floorCharge,hr,hf,hn,hm,hc,fl,sym]
  <;> congr 10 <;> apply Subsingleton.elim

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.NeedsBound.source
