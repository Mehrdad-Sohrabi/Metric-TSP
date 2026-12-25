import CloudSideSolve
import CloudSideTimeSearch
import PaperLib.Optimization.LinearProgramming.EllipsoidComplexity

/-!
# A polynomial-time covering list of original-city small sides

The LP routines use signed binary rows and return binary rational vectors.
The same executable program supplies the list and the computational
complexity certificate.
-/
namespace Reservations.Paper.SmallCut
open Turing Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity PaperLib.Optimization.EllipsoidLP
set_option maxHeartbeats 1800000

theorem asRow_poly : ComputableInPolyTime asRow recordEnc encLinearInequality :=
  (id' (encIn:=recordEnc)).of_enc_eq fun _ => rfl

section
attribute [local irreducible] encUnary encNat encRat encIntBin encList encPair

theorem solve_poly : ComputableInPolyTime solve jobEnc ratListEnc := by
  have hj := fst (encPair encUnary rowsEnc) integerListEnc
  have hc := snd (encPair encUnary rowsEnc) integerListEnc
  have hrows := (ComputableInPolyTime.map asRow_poly).comp hj.snd'
  have hs := computableInPolyTime_lpMinimize.comp ((hj.fst'.prod hrows).prod hc)
  exact optionGetDWithInput hs (const [])

theorem smallSides_poly :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ × List ℚ => smallSides p.1.1 p.1.2 p.2.1 p.2.2)
      dataEnc resultEnc :=
  candidates_poly solve_poly
end
end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.smallSides_poly
