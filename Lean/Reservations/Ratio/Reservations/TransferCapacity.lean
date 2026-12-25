import Reservations.TransferScales

/-!
# Charging a state split to its capacities

The whole fixed allocation is priced first. Grouping the variable
part by the other endpoint's state gives one local coefficient for
each ordered demand. A scale at this vertex turns the routed amount
into an upper bound on the remaining charge.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Schedule
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (S : Schedule Z) (R : S.scheme.Route)

def flat (j k i : J) (b C B : Bool) :=
  if StateTable.forced D k then (1:ℝ) else S.start j k i b C B

def variablePart (j k i : J) (b C B : Bool) :=
  if StateTable.forced D k then (0:ℝ) else S.width j k i b C B

def overhead (j : J) (C : Bool) :=
  ∑ r : J × J × Bool, ∑ B : Bool,
    mass Z j r.1 r.2.1 r.2.2 / 2 * S.flat j r.1 r.2.1 r.2.2 C B

def coefficient (j : J) (C : Bool) (v label : J × Bool) :=
  ∑ B : Bool, if S.key v.1 B = v.2 then
    mass Z j v.1 label.1 label.2 / 2 * S.variablePart j v.1 label.1 label.2 C B else 0

theorem item (j k i : J) (b C B : Bool) :
    (S.table R).fee j k i b C B = S.flat j k i b C B +
      S.variablePart j k i b C B * R.part (j,S.key j C) (k,S.key k B) (i,b) := by
  simp only [StateTable.fee,table,portion,flat,variablePart]
  split <;> simp

theorem group (j k : J) (C : Bool) (r : J × Bool) :
    (∑ B : Bool, mass Z j k r.1 r.2 / 2 * (S.table R).fee j k r.1 r.2 C B) =
      (∑ B : Bool, mass Z j k r.1 r.2 / 2 * S.flat j k r.1 r.2 C B) +
      ∑ d : Bool, S.coefficient j C (k,d) r * R.part (j,S.key j C) (k,d) r := by
  simp only [coefficient,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun d B =>
    (if S.key k B = d then mass Z j k r.1 r.2 / 2 * S.variablePart j k r.1 r.2 C B
      else 0) * R.part (j,S.key j C) (k,d) r)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro B _
  rw [sum_eq_single_of_mem (S.key k B) (mem_univ _)]
  · rw [S.item R,ite_eq_left rfl]
    ring
  intro d _ ne
  simp [Ne.symm ne]

theorem exposure (j : J) (C : Bool) :
    (S.table R).exposure j C = S.overhead j C +
      ∑ v, ∑ r, S.coefficient j C v r * R.part (j,S.key j C) v r := by
  unfold StateTable.exposure overhead
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  dsimp only
  rw [sum_comm (f:=fun d r => S.coefficient j C (k,d) r * R.part (j,S.key j C) (k,d) r),
    ← sum_add_distrib]
  exact sum_congr rfl (fun r _ => S.group R j k C r)

/-- The local numerical certificate for one stage of one owner. -/
def Room (j : J) (C : Bool) (factor allowance : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧
    (∀ v r, factor * S.coefficient j C v r ≤ d * S.scheme.weight (j,S.key j C) v r) ∧
    factor * S.overhead j C + d * S.scheme.capacity (j,S.key j C) ≤ allowance

theorem pays (j : J) (C : Bool) {factor allowance : ℝ}
    (room : S.Room j C factor allowance) :
    factor * (S.table R).exposure j C ≤ allowance := by
  obtain ⟨d,nn,local',total⟩ := room
  rw [S.exposure R,mul_add]
  refine le_trans ?_ total
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.budget _) nn)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro r _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (local' v r) (R.bounds _ _ _).1

structure Limits (raw : J → ℕ) : Prop where
  hall : S.scheme.Fits
  zero : ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) → incident D j →
    ∀ C, S.Room j C 32 (8 - 8 * tripleRate D j)
  one : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ C, S.Room j C 16384 (price q p C - p)

theorem solvent {raw : J → ℕ} (lim : S.Limits raw) : (S.table R).Solvent raw where
  zero j M top no inc C := by
    linarith only [S.pays R j C (lim.zero j M top no inc C)]
  one j q hz hp inc C := by
    linarith only [S.pays R j C (lim.one j q hz hp inc C)]

theorem solve {raw : J → ℕ} (lim : S.Limits raw) :
    ∃ T : StateTable Z, T.Solvent raw := by
  obtain ⟨R⟩ := S.scheme.route lim.hall
  exact ⟨S.table R,S.solvent R lim⟩

end Reservations.Selection.System.Transfer.Schedule
#print axioms Reservations.Selection.System.Transfer.Schedule.solve
