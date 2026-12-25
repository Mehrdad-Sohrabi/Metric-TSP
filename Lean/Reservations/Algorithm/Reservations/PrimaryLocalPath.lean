import Reservations.PrimaryLocalHall
import Reservations.PrimaryLocalFixed
/-!
# The actual two-state flow of §13

Reserve the fixed shares on every incidence except those between
two ordinary type-one marks. Route all remaining live mass with
one node per owner and state. The state split is complementary.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

namespace FixedShares
variable (F₀ : FixedShares Z) (c : PathHall.Room J)

def shared (Z : D.Family) (j k : J) : Prop :=
  number (Z j).code = 100 ∧ number (Z k).code = 100

theorem shared_symm (Z : D.Family) (j k : J) : shared Z j k ↔ shared Z k j := and_comm

def demand (Z : D.Family) (j k : J) (e : J × Bool) :=
  if shared Z j k then 16384 * mass Z j k e.1 e.2 else 0

theorem demand_nn (Z : D.Family) (j k : J) (e : J × Bool) : 0 ≤ demand Z j k e := by
  unfold demand
  split
  · exact mul_nonneg (by norm_num) (mass_nn _ _ _ _ _)
  exact le_rfl

theorem demand_symm (Z : D.Family) (j k : J) (e : J × Bool) :
    demand Z j k e = demand Z k j e := by
  rw [demand,demand,shared_symm Z j k,mass_symm Z j k]

def portion (j k i : J) (b C B : Bool) : ℝ :=
  if shared Z j k then 0 else F₀.val j k i b C B

theorem back (j k i : J) (b C B B' : Bool) (zero : number (Z j).code = 0) :
    |F₀.val k j i b B C - F₀.val k j i b B' C| ≤ 2/3 := by
  have e : F₀.val k j i b B C - F₀.val k j i b B' C =
      F₀.val j k i b C B' - F₀.val j k i b C B := by
    linarith only [F₀.complement j k i b C B,F₀.complement j k i b C B']
  rw [e]
  exact F₀.swing j k i b C B' B zero

def schedule : Schedule Z where
  scheme := PathHall.scheme (demand Z) c (demand_nn Z) (demand_symm Z)
  start := F₀.portion
  separate := fun _ => true
  nn j k i b C B := by
    unfold portion
    split
    · exact le_rfl
    exact F₀.nn _ _ _ _ _ _
  fit j k i b C B := by
    by_cases h : shared Z j k
    · simp [portion,h,(shared_symm Z j k).mp h]
    simpa only [portion,ite_eq_right h,ite_eq_right (mt (shared_symm Z k j).mp h)] using
      (F₀.complement j k i b C B).le
  lower j k i b C B B' hz := by
    simpa [portion,shared,hz] using F₀.swing j k i b C B B' hz
  upper j k i b C B B' hz := by
    simpa [portion,shared,hz] using F₀.back j k i b C B B' hz
  fixed j k i b C B hz _ := by
    simpa [portion,shared,hz] using F₀.complement j k i b C B

theorem width (j k i : J) (b C B : Bool) :
    (F₀.schedule c).variablePart j k i b C B = if shared Z j k then 1 else 0 := by
  by_cases h : shared Z j k
  · have nk : ¬StateTable.forced D k := StateTable.clear_forced (Z:=Z) h.2
    simp [Schedule.variablePart,Schedule.width,schedule,portion,nk,h,(shared_symm Z j k).mp h]
  have off : ¬shared Z k j := mt (shared_symm Z k j).mp h
  simp [Schedule.variablePart,Schedule.width,schedule,portion,off,h,F₀.complement]

theorem weight (j : J) (C : Bool) (v e : J × Bool) :
    16384 * (F₀.schedule c).coefficient j C v e =
    (F₀.schedule c).scheme.weight (j,(F₀.schedule c).key j C) v e := by
  have key (k : J) (B : Bool) : (F₀.schedule c).key k B = B := rfl
  simp only [Schedule.coefficient,key,width,sum_ite_eq',mem_univ,ite_true]
  change _ = demand Z j v.1 e / 2
  unfold demand
  split <;> ring

theorem fixed_zero (j : J) (C : Bool) (hz : number (Z j).code = 0) :
    (F₀.schedule c).overhead j C = F₀.zeroFee j C := by
  simp [Schedule.overhead,Schedule.flat,schedule,portion,shared,zeroFee,hz]

#print axioms weight
end FixedShares
end Reservations.Selection.System.Transfer
