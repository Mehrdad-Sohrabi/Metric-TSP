import Reservations.DonorNonempty

/-! # Owner prices and port metadata, independent of the edge-event estimate -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity Classical DonorTickets SharedBits DonorGeometry
open Cover.CycleTree (Represents)
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}

structure LocalData (Z : D.Family) (raw : J → ℕ) where
  recd : J → Score.Record
  pos : J → J → Score.Pick
  listed : ∀ {j k}, Adj Z j k → marked Z j → recd j ∈ Score.actual.rows (column Z j)
  used : ∀ {j k}, Adj Z j k → marked Z j → pos j k ∈ (recd j).ports
  group : ∀ {j k l}, Adj Z j k → Adj Z j l → ∀ p : D.SinglePair j,
    Z j = .single p → D.Represented (row p) → (pos j k).group = (pos j l).group →
    singletonRow D j k = singletonRow D j l ∨
      (row p = singletonRow D j k + singletonRow D j l ∧ multiple p)
  actualP : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j,
    Z j = .single p → D.Represented (row p) →
    singletonRow D j k = D.value p.i (!p.b) →
      (pos j k).side.port.role = .P ∧
        (pos j k).side.port.represented = decide (D.Represented (D.mark p.i))
  compatible : ∀ {j k}, Adj Z j k → marked Z j → marked Z k →
    (pos j k).side.port.compatible (pos k j).side.port = true
  price : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j, Z j = .single p →
    D.Represented (row p) → ∀ w : ℕ, Score.validWeight w →
      residualPrice p (firstCount p (Isolated.revise Z raw j)) w +
      w * ((if marked Z k then Port.credit (column Z j) (pos j k).side.port
        (pos k j).side.port else 0):ℝ) ≤ ((recd j).cost.atWeight w:ℝ)


def LocalData.toPositive (R : LocalData Z raw)
    (h : ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) →
      RemainderTest Z (EmptyRow.relief Z) p q (R.pos j k).side.port (R.pos k j).side.port i b) :
    PositiveRecords Z raw where
  recd := R.recd
  pos := R.pos
  listed := R.listed
  used := R.used
  group := R.group
  actualP := R.actualP
  compatible := R.compatible
  price := R.price
  bins := h
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalData.toPositive
