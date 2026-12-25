import CloudCoverSelect
import CloudCoverLookupTime

/-! Runtime of the deterministic designation pass. -/
namespace Reservations.Paper.DirectedLP
open Turing Turing.MultiTapeTM ComputableInPolyTime SmallCut
set_option maxHeartbeats 95000
set_option maxRecDepth 7400

abbrev assignmentEnc := encPair ratListEnc (encList pairEnc)
abbrev selectEnc := encPair circuitEnc ratListEnc

section
attribute [local irreducible] encUnary encNat encIntBin encRat encPair encList

theorem matches_time :
    ComputableInPolyTime
      (fun p : (List ℚ × ℕ) × Pair => p.2.2 == p.1.2 && !(p.1.1.getD p.2.1 0 == 0))
      (encPair (encPair ratListEnc encNat) pairEnc) encBool := by
  have hp := fst (encPair ratListEnc encNat) pairEnc
  have hi := snd (encPair ratListEnc encNat) pairEnc
  have hz := lookup_time.comp (hp.fst'.prod hi.fst')
  exact bool_and' (beq hi.snd' hp.snd') (bool_not.comp (is_zero_time.comp hz))
#print axioms matches_time

theorem active_time :
    ComputableInPolyTime (fun p : (Circuit × List ℚ) × ℕ => active p.1.1 p.1.2 p.2)
      (encPair selectEnc encNat) addrEnc := by
  have hc := fst selectEnc encNat
  have hd := snd selectEnc encNat
  have hl := filterWith matches_time (hc.snd'.prod hd) hc.fst'.fst'
  exact (ComputableInPolyTime.map (fst encNat encNat)).comp hl

#print axioms active_time

theorem chosen_time :
    ComputableInPolyTime (fun p : (Circuit × List ℚ) × ℕ => chosen p.1.1 p.1.2 p.2)
      (encPair selectEnc encNat) encNat := listGetDWithInput active_time (const 0) 0

theorem assignments_time :
    ComputableInPolyTime (fun p : Circuit × List ℚ => assignments p.1 p.2)
      selectEnc (encList pairEnc) :=
  mapWith ((snd selectEnc encNat).prod chosen_time) id' (fst circuitEnc ratListEnc).snd'

attribute [local irreducible] active chosen assignments expand cover

theorem book_time {solve : Solver} (h : ComputableInPolyTime solve solverEnc ratListEnc) :
    ComputableInPolyTime (book solve) queryEnc assignmentEnc := by
  unfold book
  have hc := (expand_time.comp (fst plansEnc ratListEnc)).fst'
  have hz := cover_time h
  exact hz.prod (assignments_time.comp (hc.prod hz))

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.book_time
