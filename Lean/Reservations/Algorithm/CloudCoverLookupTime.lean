import CloudCoverProjectTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-! Rational lookups use a length-capped binary index. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 300000
set_option maxRecDepth 7400

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem lookup_time : ComputableInPolyTime
    (fun p : List ℚ × ℕ => p.1.getD p.2 0) (encPair ratListEnc encNat) encRat :=
  listGetD_binary (encA:=encRat) (encL:=encList encRat) 0
    (fst ratListEnc encNat) (snd ratListEnc encNat)

theorem is_zero_time :
    ComputableInPolyTime (fun x : ℚ => x == 0) encRat encBool :=
  beq (id' (encIn:=encRat)) (const 0)

theorem is_one_time :
    ComputableInPolyTime (fun x : ℚ => x == 1) encRat encBool :=
  beq (id' (encIn:=encRat)) (const 1)
end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.lookup_time
