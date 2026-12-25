module

public import Deterministic.NormalizeTime
public import Deterministic.Rounding
import MetricTSP.Algorithm.EulerPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
## Runtime with a supplied LP edge vector

The only computational premise is a polynomial bound for the construction of
the repaired multigraph. Computing the cost multiplier and shortcutting the
result are included in the machine.
-/

@[expose] public section

namespace Reservations
open MetricTSP Turing Turing.MultiTapeTM

def RepairPoly (A : Repair) : Prop :=
  ComputableInPolyTime A (encPair natEncoding vectorEncoding) edgesEncoding

theorem finish_poly {A : Repair} (ha : RepairPoly A) :
    ComputableInPolyTime (finish A) (encPair natEncoding vectorEncoding) natEncoding := by
  have hi := ComputableInPolyTime.fst natEncoding vectorEncoding
  have hn := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hi
  exact eulerShortcut_polyTime.comp (hn.prod ha)

theorem supplied_poly {A : Repair} (ha : RepairPoly A) :
    ComputableInPolyTime (supplied A) suppliedEncoding natEncoding := by
  have htable := normalize_poly.comp (ComputableInPolyTime.fst matrixEncoding vectorEncoding)
  have hx := ComputableInPolyTime.snd matrixEncoding vectorEncoding
  exact (finish_poly ha).comp (htable.prod hx)

theorem supplied_machine {A : Repair} (ha : RepairPoly A) :
    Machine suppliedEncoding natEncoding (supplied A) :=
  compile (supplied_poly ha)

theorem supplied_machine_spec {A : Repair} (htime : RepairPoly A) (hcost : RepairBound A) :
    Machine suppliedEncoding natEncoding (supplied A) ∧
    ∀ {n : ℕ}, 3 ≤ n → ∀ c : Prices n, Metric c →
      ∀ xs : List ℚ, xs.length = (edgePairs n).length →
        IsHeldKarpFeasible (edgeVec n xs) →
        Delivers c (edgeVec n xs) (supplied A (input c, xs)) :=
  ⟨supplied_machine htime, fun hn c hc xs hl hx => supplied_spec hcost hn c hc xs hl hx⟩

end Reservations
