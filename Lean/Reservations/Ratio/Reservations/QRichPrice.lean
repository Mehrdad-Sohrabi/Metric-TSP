import Reservations.QRichFlow
/-! # §13. Use the raised counts and the new high prices together -/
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
theorem rich_menus (v : LocalMenus Z (booked Z raw) M)
    (s : SheetsRich Z raw M)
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

namespace Turning
open CompleteIncidence
variable (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i)
    (hi : high p) (ok : D.height (D.mark p.k) < D.ht i ∨ ¬twice D (row q))
include reg hh h e hp hq t hi ok
theorem rich_prices (w : SheetsRich Z raw M)
    (pick : Pick Z p (raw j)) (rp : D.Represented (row p)) (rq : D.Represented (row q))
    :
    Due Z (total Z raw) M j k i b ∧ Due Z (total Z raw) M k j i b := by
  have bill := actual reg hh h e hp hq t hi ok raw
  have price : let z := 1024 + ticks D (HighExact.segment Z p k i b)
               z ≤ (quote M j k (D.value i b):ℝ) ∧ z ≤ (quote M k j (D.value i b):ℝ) := by
    by_cases tw : twice D (row p)
    · exact LocalMenus.upper_double reg hh w.localMenus h e hp hq rq t hi tw pick ((w p hp rp).high_rate hi tw)
    exact w.upper reg hh h e hp hq rp rq t hi tw
  unfold Due
  rw [adjusted_symm Z _ j k]
  exact ⟨bill.trans price.1,bill.trans price.2⟩

end Turning
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Turning.rich_prices
