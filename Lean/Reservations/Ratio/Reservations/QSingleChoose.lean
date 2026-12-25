import Reservations.QGeneralFlow
import Reservations.ZeroNextMenuExtra
/-! # §13. Retain the upper and lower single price ranges when choosing every physical row -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry PartnerCharge SharedBits
open Isolated (revise)
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def Flexible (p : D.SinglePair j) (m : Menu (A:=A)) : Prop :=
  low p → ¬twice D (row p) → ¬paired p → LowerOne.ExactPlus p m

def FlexibleRows (Z : D.Family) (M : J → Menu (A:=A)) : Prop :=
  ∀ {j : J} (p : D.SinglePair j), Z j = .single p → D.Represented (row p) → Flexible p (M j)

include reg hh
theorem flex_fit (hp : Z j = .single p) (rep : D.Represented (row p))
    (pick : Pick Z p (raw j)) : ∃ m, FittedExact Z raw p m ∧ Flexible p m := by
  by_cases yes : low p ∧ ¬twice D (row p) ∧ ¬paired p
  · obtain ⟨lo,tw,no⟩ := yes
    obtain ⟨m,r,u,v,w⟩ := LowerOne.realize_extra reg hh hp rep lo no tw pick
    exact ⟨m,⟨r,fun _ q => (no q).elim,fun _ _ _ => ⟨u,v⟩,
      fun hi => (lo.ne' hi).elim,fun t => (tw t).elim⟩,fun _ _ _ => w⟩
  obtain ⟨m,r⟩ := fit_exact_exists reg hh hp rep pick
  exact ⟨m,r,fun lo tw no => (yes ⟨lo,tw,no⟩).elim⟩

theorem flex_exists (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j)) :
    ∃ M, SheetsExact Z raw M ∧ FlexibleRows Z M := by
  have one (j : J) : ∃ m, ∀ (p : D.SinglePair j), Z j = .single p →
      D.Represented (row p) → FittedExact Z raw p m ∧ Flexible p m := by
    by_cases active : marked Z j
    · obtain ⟨p,hp,rep⟩ := active
      obtain ⟨m,h⟩ := flex_fit reg hh hp rep (sel j p hp)
      refine ⟨m,fun q hq _ => ?_⟩
      obtain rfl := Profile.single.inj (hp.symm.trans hq)
      exact h
    exact ⟨⟨EmptyRow.sheet false false, fun _ => ⟨0,Absent.g0⟩⟩,
      fun p hp rep => (active ⟨p,hp,rep⟩).elim⟩
  choose M h using one
  exact ⟨M,fun {_} p hp rep => (h _ p hp rep).1,fun {_} p hp rep => (h _ p hp rep).2⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.flex_exists
