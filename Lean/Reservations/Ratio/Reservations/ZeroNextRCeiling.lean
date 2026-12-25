import Reservations.ZeroNextRBound
import Reservations.ZeroNextMenuExtra
import Reservations.DonorNextExactSelection
/-! # §13. Revised nominal cost for actual ordinary sheets -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {raw : J → ℕ}

include reg hh
theorem ceiling (hp : Z j = .single p) (yes : Eligible p) : ⌈bill Z p⌉₊ ≤ 1856 := by
  obtain ⟨u,t,a,d,lt,h⟩ := id yes.1
  let B : RowPair D (row p) := ⟨u,t,a,d,lt,h⟩
  rcases yes.2.2.2 with lo|hi
  · have l := below reg hh lo B
    obtain ⟨r,rel⟩ := LowerOne.select B hh l yes.2.2.1
    apply le_trans (Nat.ceil_le.mpr (lower_cap reg hh B l yes.2.2.1 yes.2.1 hp lo rel))
    cases r <;> cases decide (owned p) <;> decide
  obtain ⟨r,rel⟩ := HighExact.select reg hh hi B
  apply le_trans (Nat.ceil_le.mpr (higher_cap reg hh hp hi yes.2.1 rel))
  cases r <;> cases decide (owned p) <;> decide

theorem menus (v : LocalMenus Z (booked Z raw) M)
    (s : SheetsExact Z raw M)
    (extra : ∀ {j} (p : D.SinglePair j), Z j = .single p → D.Represented (row p) →
      low p → ¬twice D (row p) → ¬paired p → LowerOne.ExactPlus p (M j)) :
    LocalMenus Z (raised Z raw) M := by
  intro j k a p hp rep
  by_cases yes : Eligible p
  swap
  · rw [off hp yes]
    exact v a p hp rep
  rw [on hp yes,firstCount,ite_eq_left rep]
  rcases yes.2.2.2 with lo|hi
  · obtain ⟨B,r,rel,pay⟩ := extra p hp rep lo yes.2.1 yes.2.2.1
    exact pay _ (Nat.ceil_le.mpr
      (lower_cap reg hh B (below reg hh lo B) yes.2.2.1 yes.2.1 hp lo rel))
  obtain ⟨B,r,rel,_,pay⟩ := ((s p hp rep).higherOne hi yes.2.1).2
  exact pay _ (Nat.ceil_le.mpr (higher_cap reg hh hp hi yes.2.1 rel))

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.ceiling
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.menus
