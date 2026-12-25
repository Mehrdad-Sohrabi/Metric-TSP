import Reservations.ZeroNextRDoubleForms
/-! # §13. Actual low/low R prices when both residuals are doubled -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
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
def benchmark (mate : Bool) : Port :=
  if mate then DonorTickets.Absent.p167 else DonorTickets.Absent.p139

def price (a b : Bool) : ℕ := if a then (if b then 512 else 480) else if b then 480 else 864

theorem evaluated (a b : Bool) : (benchmark a).weight (benchmark b) = price a b := by
  cases a <;> cases b <;> decide +kernel

theorem single_slot (p : D.SinglePair j) (lo : low p) (first : Bool)
    (label : (if first then (DoubleSheet.which p).table.upper
      else (DoubleSheet.which p).table.upper').side.port.role = .R) :
    RSingle.same (if first then (DoubleSheet.which p).table.upper
      else (DoubleSheet.which p).table.upper').side.port (benchmark (decide (paired p))) := by
  by_cases pr : paired p <;> by_cases own : D.Represented (D.mark p.i) <;> cases first <;>
    simp only [DoubleSheet.which,lo,pr,own,↓reduceIte,decide_true,decide_false,
      Bool.false_eq_true] at label ⊢ <;> first | exact ⟨rfl,rfl⟩ | contradiction

variable (sel : SheetsExact Z raw M) (o : Ordinary p q i) (lo : low p) (lo' : low q)
    (tw : twice D (row p)) (tw' : twice D (row q))

include reg hh hp e sel o lo lo' tw
theorem slot_price :
    RSingle.same ((M j).pick (D.value i b)).side.port (benchmark (decide (paired p))) := by
  have s := sel p hp tw.repr
  have r := (s.localRow.port e.left ⟨k,e.slot⟩).2.label
  rw [role,ite_eq_right o.right,ite_eq_right o.left,ite_eq_right o.apart] at r
  obtain ⟨B,_,w⟩ := s.doubled tw
  have h : ((M j).pick (D.value i b)).side.port =
      (if decide (b = B.d) then (DoubleSheet.which p).table.upper
      else (DoubleSheet.which p).table.upper').side.port := by
    rw [w,show (((DoubleSheet.which p).table.plan B).menu.pick (D.value i b)) =
      (DoubleSheet.which p).table.choice B (RSingle.entry e) from Plan.pick _ hh (RSingle.entry e)]
    have lt := of_decide_eq_true (up_low reg hh e o lo lo')
    by_cases same : b = B.d <;> simp [DoubleSheet.choice,RSingle.entry,o.right.symm,lt,same]
  rw [h] at r ⊢
  exact single_slot p lo _ r

include hq tw'
theorem quote_double :
    quote M j k (D.value i b) = price (decide (paired p)) (decide (paired q)) :=
  ((slot_price reg hh hp e sel o lo lo' tw).weight
    (slot_price reg hh hq e.flip sel o.flip lo' lo tw')).trans (evaluated _ _)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.quote_double
