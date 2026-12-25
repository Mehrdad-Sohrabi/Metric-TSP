import CloudCoverOffers
import CloudCoverZero
import CloudJointMachine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Identifiers and prices of the primary and extra physical edges.
The extra copies include ordered pairs of either root copy, so a loop
after identifying the twins emits no physical edge. -/
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Cover Paths.Graphic Flex SmallCut
set_option maxHeartbeats 1650000
set_option maxRecDepth 8400

def factor : ℚ := 0.54534359

def blank (i : ℕ) : Arm := ((0,i),0,[])

def ordinaryBid (q : Header) (amount : ℚ) (i : ℕ) : Bid :=
  (q,factor * amount,blank i,blank 0)

def twinCity (n r i : ℕ) := if i == n then r else i

def extraBid (p : MatrixInput) (r : ℕ) (e : Pair) : Bid :=
  let f := (twinCity p.1 r e.1,twinCity p.1 r e.2)
  let loop := f.1 == f.2
  ordinaryBid (0,(0,0),e) (if loop then 0 else matrixAt p f)
    (if loop then 0 else Cable.tie f + 1)

def extras (p : MatrixInput) (r : ℕ) :=
  (indices (p.1+1)).map (extraBid p r)

noncomputable section
open Purchase Purchase.Offer Purchase.Offer.Diagram
variable {n : ℕ} {P I C : Type} [Fintype C] [Fintype I] [DecidableEq I]
  {u : P → ℕ} {d : Dir I → ℕ} {c : Prices n} {r : Fin n}
  {F : Offer n I P C}

theorem factor_eq : (factor : ℝ) = p := by norm_num [factor,p]

theorem twinCity_eq (r : Fin n) (i : Fin (n+1)) :
    twinCity n r.val i.val = (mergeMap r i).val := by
  cases i using Fin.lastCases with
  | last => simp [twinCity]
  | cast i => simp [twinCity,i.isLt.ne]

theorem extra_bid_eq (c : Prices n) (r : Fin n) (e : Purchase.Pair n) :
    extraBid (input c) r.val (plainPair e) =
      ordinaryBid (0,(0,0),plainPair e) ((collapse r e).map c |>.getD 0)
        (code Scan.number (collapse r e)) := by
  unfold extraBid
  change ordinaryBid (0,(0,0),(e.1.val,e.2.val))
    (if (twinCity n r.val e.1.val == twinCity n r.val e.2.val) then 0 else
      matrixAt (input c) (twinCity n r.val e.1.val,twinCity n r.val e.2.val))
    (if (twinCity n r.val e.1.val == twinCity n r.val e.2.val) then 0 else
      Cable.tie (twinCity n r.val e.1.val,twinCity n r.val e.2.val)+1) = _
  rw [twinCity_eq,twinCity_eq,matrixAt_spec,Cable.tie_eq]
  by_cases h : mergeMap r e.1 = mergeMap r e.2
  · simp [collapse,h,code,plainPair]
  have hn : (mergeMap r e.1).val ≠ (mergeMap r e.2).val := fun e => h (Fin.ext e)
  simp [collapse,h,hn,code,plainPair]

theorem extra_valid (u : P → ℕ) (d : Dir I → ℕ) (c : Prices n) (r : Fin n)
    (j : C) (e : Purchase.Pair n) (hp : F.buy j = .extra (collapse r e))
    (he : F.edge j = e) :
    ValidBid F (realCost c) Scan.number u d j (extraBid (input c) r.val (plainPair e)) := by
  rw [extra_bid_eq]
  constructor
  · simp [header,scope,hp,Wall.Scope.direction,code,tag,he,ordinaryBid,plainPair]
  · change ((factor * ((collapse r e).map c |>.getD 0) : ℚ) : ℝ) = costs F (realCost c) j
    rw [Rat.cast_mul,factor_eq,costs,hp,Buy.value]
    cases collapse r e <;> simp [Purchase.price,realCost]
  · intro b
    rw [hp]
    cases b <;> rfl
  · intro b k
    cases b <;> simp [arm,ordinaryBid,blank,triggered,hit,hp]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.extra_valid
