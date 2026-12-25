import Reservations.DonorNextExactPaid
import Reservations.QDoubleTrace

/-! # §13. Complete-pair excess on the double high residual without any lower-mark exclusions -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighDouble
open LocalBits UpperPanel SharedBits PartnerCharge HighExact
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : ResidualPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p)

def cell (z : PanelState) (v : F) (s : Coins) : ℕ :=
  if z none = z (some 0) ∧ z (some 0) = z (some 2) ∧ v ≠ 0 ∧ s 0 = true ∧ s 1 = true ∧
      priorCover (z none) (z (some 0)) (z (some 1)) (z (some 2)) (z (some 3))
        (s 2) (s 3) (s 4) = true then 1 else 0

def form (a h k : F) (z : PanelState) : F := a*z none + h*z (some 1) + k*z (some 3)
def amount (a h k : F) := 4 * ∑ z : PanelState, ∑ s : Coins, cell z (form a h k z) s

set_option maxHeartbeats 19000000 in
theorem worst : ∀ a h k : F, amount a h k ≤ 72 := by decide +kernel

theorem special : amount 1 1 1 = 40 := by decide +kernel

def lifted := 2 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins, cell (z ∘ some) (z none) s

set_option maxHeartbeats 11000000 in
theorem lifted_ok : lifted ≤ 72 := by decide +kernel

include reg hh adj hp hq eq e
theorem detected (hit : segment Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    x (D.value B.k B.d) = x (D.value B.t B.e) ∧ x (D.value B.t B.e) = x (D.value B.z B.f) ∧
    cell (observe B.rows x) (x (D.mark p.i)) (QDouble.orientation B i b s) = 1 := by
  have E := edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have event := hit.1
  have z : x (row p) = 0 := by rw [m];exact event.1.1.2.1.2.2.2.1
  have same : x (D.value B.k B.d) = x (D.value B.t B.e) := by
    have zz := z
    rw [B.left,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  obtain ⟨t,cov⟩ := CompleteIncidence.active_forces reg hh adj hp hq eq opp event.1.1 event.2 hit.2
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event.1.1 event.2
  have top := event.1.1.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  have cv := QDouble.prior_of_physical hh B m.symm z cov
  have cd := cv
  simp only [prior,priorCover,Bool.and_eq_true,decide_eq_true_eq] at cd
  have same' := add_right_cancel (cd.1.1.1.trans (double_zero _).symm)
  refine ⟨top,event.1.1.2.1.2.2.2.2.1,t,same,same',?_⟩
  unfold cell
  apply ite_eq_left
  exact ⟨same,same',hit.2,decide_eq_true pos.2.2,decide_eq_true event.1.1.2.1.2.2.2.2.2,cv⟩
end HighDouble

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.worst
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.detected
