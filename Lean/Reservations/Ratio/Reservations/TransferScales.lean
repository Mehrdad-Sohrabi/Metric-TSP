import Reservations.TransferBilateral
import Reservations.TransferCellLinks

/-!
# Merged and separated capacities for the two flows

An owner with a state-independent allowance has one vertex. An
owner on a represented path has two, one for each state. A share
may include a fixed part in each direction. The remainder is
split with the Hall fraction. This also supports an eligible
endpoint taking a fraction (1 ± η)z of the unit with z ≤ 1/2.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}

/-- The fixed allocations on the two ends leave a common nonnegative
residual. The last three properties are needed only at type zero. -/
structure Schedule (Z : D.Family) where
  scheme : Routing.Scheme (J × Bool) (J × Bool)
  separate : J → Bool
  start : J → J → J → Bool → Bool → Bool → ℝ
  nn : ∀ j k i b C B, 0 ≤ start j k i b C B
  fit : ∀ j k i b C B, start j k i b C B + start k j i b B C ≤ 1
  lower : ∀ j k i b C B B', number (Z j).code = 0 →
    |start j k i b C B - start j k i b C B'| ≤ 2/3
  upper : ∀ j k i b C B B', number (Z j).code = 0 →
    |start k j i b B C - start k j i b B' C| ≤ 2/3
  fixed : ∀ j k i b C B, number (Z j).code = 0 → separate k = true →
    start j k i b C B + start k j i b B C = 1

namespace Schedule
variable (S : Schedule Z) (R : S.scheme.Route)

def key (j : J) (C : Bool) := if S.separate j then C else false

def width (j k i : J) (b C B : Bool) :=
  1 - (S.start j k i b C B + S.start k j i b B C)

theorem width_nn (j k i : J) (b C B : Bool) : 0 ≤ S.width j k i b C B :=
  sub_nonneg.mpr (S.fit _ _ _ _ _ _)

include R in
def portion (j k i : J) (b C B : Bool) :=
  S.start j k i b C B + S.width j k i b C B *
    R.part (j,S.key j C) (k,S.key k B) (i,b)

theorem range (j k i : J) (b C B : Bool) : 0 ≤ S.portion R j k i b C B ∧
    S.portion R j k i b C B ≤ 1 := by
  have z := R.bounds (j,S.key j C) (k,S.key k B) (i,b)
  have h := S.width_nn j k i b C B
  unfold portion
  refine ⟨add_nonneg (S.nn _ _ _ _ _ _) (mul_nonneg h z.1),?_⟩
  refine le_trans (add_le_add_right (mul_le_of_le_one_right h z.2) _) ?_
  unfold width
  linarith only [S.nn k j i b B C]

theorem complement (j k i : J) (b C B : Bool) :
    S.portion R j k i b C B + S.portion R k j i b B C = 1 := by
  have pair := R.complement (j,S.key j C) (k,S.key k B) (i,b)
  unfold portion width
  rw [eq_sub_of_add_eq (by rw [add_comm]; exact pair :
    R.part (k,S.key k B) (j,S.key j C) (i,b) + R.part (j,S.key j C) (k,S.key k B) (i,b) = 1)]
  ring

private theorem mix {a b c d t : ℝ}
    (lo : |a-b| ≤ 2/3) (hi : |c-d| ≤ 2/3) (r : 0 ≤ t ∧ t ≤ 1) :
    |(a+(1-(a+c))*t) - (b+(1-(b+d))*t)| ≤ 2/3 := by
  obtain ⟨u,v⟩ := abs_le.mp lo
  obtain ⟨y,z⟩ := abs_le.mp hi
  have nn := sub_nonneg.mpr r.2
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right u nn,mul_le_mul_of_nonneg_right z r.1]
  linarith only [mul_le_mul_of_nonneg_right v nn,mul_le_mul_of_nonneg_right y r.1]

theorem swing (j k i : J) (b C B B' : Bool) (h0 : number (Z j).code = 0) :
    |S.portion R j k i b C B - S.portion R j k i b C B'| ≤ 2/3 := by
  have lo := S.lower j k i b C B B' h0
  by_cases state : S.separate k = true
  · simpa only [portion,width,S.fixed j k i b C B h0 state,S.fixed j k i b C B' h0 state,
      sub_self,zero_mul,add_zero] using lo
  have e : S.key k B = S.key k B' := by simp [key,state]
  unfold portion width
  rw [e]
  exact mix lo (S.upper j k i b C B B' h0) (R.bounds _ _ _)

def table : StateTable Z where
  val := S.portion R
  bounds := S.range R
  flip := S.complement R
  swing := S.swing R

end Schedule
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Schedule.table
