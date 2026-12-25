import Reservations.PortSwitch
import Reservations.DonorNextLevels
/-! # §13. All actual D,D edges have at most 1024 remaining counts
One endpoint pays the active part. The remaining inactive mass is
bounded without independence of the rest of the lower rows.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity Classical FixedShares SharedBits DonorTickets
set_option maxHeartbeats 4600000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (adj : Adj Z j k)
    (hp : Z j = .single p) (hq : Z k = .single q)
    (e : D.mark j = D.mark k + D.value i b)

include reg hh adj hp hq e in
theorem partners (same : p.i = q.i) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ 1024 := by
  have E := PortLaw.edge reg hh adj p q e
  have opp := E.d_bit hh same
  have link := E.twice_lower hh same
  rcases lt_trichotomy (D.height (D.mark p.k)) (D.ht p.i) with hi|tie|lo
  · apply le_trans _ (Switched.double_1024 reg hh adj hp hq hi same opp e)
    apply ticks_mono
    intro x s hit
    exact ⟨hit.1,fun a => hit.2.1 (.inl a),fun a => hit.2.2 (.inl a)⟩
  · have eq := tie
    rw [same,E.same] at eq
    exact (E.not_both reg hh tie eq).elim
  apply le_trans _ (EmptyRow.inactive_limit reg hh adj e p.k)
  apply ticks_mono
  intro x s hit
  refine ⟨hit.1,fun act => ?_⟩
  by_cases left : s p.i = p.b
  · exact hit.2.1 (.inr ⟨p,i,b,hp,⟨lo,i,b,link⟩,hit.1,link.symm,act,left⟩)
  rw [same,opp] at left
  have right : s q.i = q.b := by
    cases t : s q.i <;> cases u : q.b <;> simp [t,u] at left ⊢
  rw [same,E.same] at link lo
  rw [E.same] at act
  exact hit.2.2 (.inr ⟨q,i,b,hq,⟨lo,i,b,link⟩,hit.1.swap,link.symm,act,right⟩)

def Dcheck (L : List Port) : Bool :=
  let a := L.filter fun p => p.role == .D
  a.all fun p => a.all fun q => p.weight q == 1024

theorem Dcount (I : Bool) : Dcheck (checkedColumns.ports I) = true := by
  cases I <;> decide +kernel

theorem listedD {P Q : Port} {I : Bool}
    (m : P ∈ checkedColumns.ports I) (n : Q ∈ checkedColumns.ports I)
    (a : P.role = .D) (b : Q.role = .D) : P.weight Q = 1024 := by
  have u := List.all_eq_true.mp (Dcount I) P (List.mem_filter.mpr ⟨m,by rw [a];rfl⟩)
  exact beq_iff_eq.mp (List.all_eq_true.mp u Q (List.mem_filter.mpr ⟨n,by rw [b];rfl⟩))

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.partners
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.listedD
