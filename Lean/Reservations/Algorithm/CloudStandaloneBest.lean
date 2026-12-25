import CloudCoverFairAmountTime
import CloudExteriorSelectEdit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Maximize the signed objective on the recovered masks. Ties go to the
first maximizer. A fallback is used only on an empty list. -/
namespace Reservations.Paper.Fair.Search
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP SignedJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000

def bestMask (score : Book → Bits → ℚ) (recover : Book → Bits → Bits)
    (p : Book) (zs : Rows) : Bits :=
  Exterior.Code.choose (score p) (zs.map (recover p)) []

theorem bestMask_spec (score : Book → Bits → ℚ) (recover : Book → Bits → Bits)
    (p : Book) {zs : Rows} (hne : zs ≠ []) :
    bestMask score recover p zs ∈ zs.map (recover p) ∧
      ∀ z ∈ zs, score p (recover p z) ≤ score p (bestMask score recover p zs) := by
  have h := Exterior.Code.choose_spec (score p) (zs.map (recover p)) []
    (by simpa using hne)
  exact ⟨h.1, fun _ hz => h.2 _ (List.mem_map_of_mem hz)⟩

theorem le_bestMask (score : Book → Bits → ℚ) (recover : Book → Bits → Bits)
    (p : Book) {zs : Rows} {z : Bits} (hz : z ∈ zs) :
    score p (recover p z) ≤ score p (bestMask score recover p zs) :=
  (bestMask_spec score recover p (List.ne_nil_of_mem hz)).2 z hz

attribute [local irreducible] encRat encUnary encNat encList encPair

theorem bestMask_poly {score : Book → Bits → ℚ} {recover : Book → Bits → Bits}
    (hs : ComputableInPolyTime (fun w : Book × Bits => score w.1 w.2)
      (encPair bookEnc nodeCode) encRat)
    (hr : ComputableInPolyTime (fun w : Book × Bits => recover w.1 w.2)
      (encPair bookEnc nodeCode) nodeCode) :
    ComputableInPolyTime (fun w : Book × Rows => bestMask score recover w.1 w.2)
      (encPair bookEnc nodesCode) nodeCode := by
  have p := fst bookEnc nodesCode
  have masks := mapWith hr p (snd bookEnc nodesCode)
  let src := encPair bookEnc nodesCode
  exact Exterior.Code.choose_time (price := fun w : Book × Rows => score w.1)
    [] masks (hs.comp ((fst src nodeCode).fst'.prod (snd src nodeCode)))

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.le_bestMask
#print axioms Reservations.Paper.Fair.Search.bestMask_poly
