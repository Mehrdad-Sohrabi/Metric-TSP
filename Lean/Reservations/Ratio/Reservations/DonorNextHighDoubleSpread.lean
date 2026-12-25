import Reservations.DonorNextRich

/-! # §13. The stronger represented P double tariff in both directions -/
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


namespace HighSpread

def both (P Q : Port) : ℕ := min (P.weight Q) (Q.weight P)

def transferTest (Q : Port) : Bool :=
  if Q.role = .Q ∧ Q.cat = 5 ∧ 1024 ≤ both Absent.p8 Q then
    decide ((if Q.reps = 2 then 1136 else 1152) + both Absent.p8 Q ≤ 2 * both Absent.p11 Q)
  else true

set_option maxHeartbeats 32000000 in
theorem checked : (checkedColumns.ports false).all transferTest = true := by decide +kernel

theorem transfer {Q : Port} {n : ℕ} (mem : Q ∈ checkedColumns.ports false)
    (role : Q.role = .Q) (cat : Q.cat = 5)
    (base : 1024 ≤ n) (paid : QSingle.Pays false Q n) :
    (if Q.reps = 2 then 1136 else 1152) + n ≤ 2 * (Absent.p11.weight Q) ∧
    (if Q.reps = 2 then 1136 else 1152) + n ≤ 2 * (Q.weight Absent.p11) := by
  have v := paid Absent.p8 (List.mem_of_getElem? (i:=8) rfl) rfl rfl
  have a : n ≤ both Absent.p8 Q := le_min v.1 v.2
  have t := List.all_eq_true.mp checked Q mem
  rw [transferTest,ite_eq_left ⟨role,cat,base.trans a⟩,decide_eq_true_eq] at t
  have b := (add_le_add_right a _).trans t
  exact ⟨b.trans (Nat.mul_le_mul_left _ (min_le_left ..)),b.trans (Nat.mul_le_mul_left _ (min_le_right ..))⟩

open SharedBits PartnerCharge CompleteIncidence
variable {x : Mask A} {s : J → Bool}
    (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i)

include reg hh h hp hq t
theorem cut_or_covered (hit : live Z j k i b x s) (act : x (D.mark p.k) = 0) :
    (preliminary Z p x s ∧ ¬primary Z j x s ∧ cutOwner Z p x s) ∨
      ((Z i).protectedAt x s ∧ (x (D.mark p.i) = 0 → s p.i = p.b)) := by
  have E := edge reg hh h p q hit.2.1.2.2.1
  have opp := E.flip.p_ne hh t
  by_cases seen : (Z i).protectedAt x s
  · exact .inr ⟨seen,fun lo => (lower_positive reg hh h hp hq t opp hit act lo).2.2⟩
  have pos := CompleteIncidence.positive reg hh h hq t opp p hit act
  have mark := E.flip.owner hh t
  rw [t] at mark
  have c : cutOwner Z p x s := ⟨pos,i,mark,seen⟩
  exact .inl ⟨⟨fun r => hit.2.2.1 (.inl r),.inl c⟩,
    fun v => hit.2.2.1 (.inr (.inr ⟨h.facts.1.1,v⟩)),c⟩

end HighSpread

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.transfer
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.cut_or_covered
