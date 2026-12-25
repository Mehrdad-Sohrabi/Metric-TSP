import Reservations.IsoTodayOwner
import Reservations.PaperZeroData
import Reservations.TransferMassThree
/-!
# §13, actual type-zero boundaries of an isolated owner

The low and unrepresented cases give bounds on the post-omission
live edge itself. The represented case bounds it together with the
actual primary count, uniformly over all incident boundary labels.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype I] [Fintype J] {j y i : J} {b : Bool} {Z : D.Family} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
variable (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    (bd : ZeroData.boundary D j y (i,b))

include reg hh bd
theorem boundary_actual (q : D.SinglePair j) : Boundary q y i b :=
  edge_boundary reg hh q bd.2.2.1 bd.2.1.1 bd.2.2.2

include hz hp
theorem live_eligible (x : Mask A) (s : J → Bool) (ev : live Z j y i b x s) :
    eligible q i b x s ∧ ¬primary Z j x s := by
  have off : ¬(Profile.single q).protectedAt x s := by
    rw [←hz]
    exact fun h => ev.2.2.1 (.inl h)
  have no : ¬full D y x := fun h => ev.2.2.2 (.inr (.inl ⟨no_code bd.2.1.1,.inl h⟩))
  exact ⟨eligible_of_pair (boundary_actual reg hh bd q) hp ev.2.1 off no,
    fun h => ev.2.2.1 (.inr (.inr ⟨by rw [hz,code_single q hp],h⟩))⟩

theorem mass_le_charge : mass Z j y i b ≤ charge q i b := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply D.mean_mono
  exact fun x s => ind_imp (fun h => (live_eligible reg hh hz hp bd x s h).1)

variable {l : I → V × V} (hg : Represents l D.raw univ)
include hg
theorem live_joint (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i) (yes : D.Represented (D.mark q.k)) :
    primaryCount Z j + 16384 * mass Z j y i b ≤ counted D j (promoted q (primary Z j)) + 1440 := by
  exact joint_estimate reg hh hg (boundary_actual reg hh bd q) tw hi yes
    (live_eligible reg hh hz hp bd)

theorem live_off (tw : twice D (row q))
    (hi : D.height (D.mark q.k) = D.ht q.i) (yes : D.Represented (D.mark q.k))
    (off : W q ≠ D.value i (!b)) : 16384 * mass Z j y i b ≤ 2*(640:ℝ) := by
  have top : D.Top (D.ht q.i) (D.mark q.k) := hi ▸ D.height_top reg (hh.nz q.k)
  exact (mul_le_mul_of_nonneg_left (mass_le_charge reg hh hz hp bd)
    (by norm_num : (0:ℝ) ≤ 16384)).trans
    (off_partner hh (boundary_actual reg hh bd q) hg reg.complete tw.repr top yes off)

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.live_joint
#print axioms Reservations.Selection.System.Transfer.Isolated.live_off
