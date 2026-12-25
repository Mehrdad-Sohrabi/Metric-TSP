import CloudThirdRate
import CloudThirdPriceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Deterministic third comparison for the signed input. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {u : I → ℝ} {r t w : J → ℝ}
    {row : I → Row} {own : J → Owner}


theorem Reads.thirdTrials_spec {solve : JoinSolver} (h : Reads p D e B edge (D.ordinary u r t) w row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw) (hh : D.Distinct)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hu : D.UnmarkedSupport u) (hw : ∀ j, 0 ≤ w j) :
    ∃ z ∈ thirdTrials solve p, ∃ y : Mask A, Encoded D row z y ∧
      D.third u r t w ≤ D.val u r t w y +
        1/1000000000*((∑ i, |u i|) + ∑ j, (|w j|+|r j|+|t j|)) := by
  obtain ⟨H,ha,hf⟩ := h.rateThird_spec hh hc hb hu
  exact h.runWith_spec hh hc hb ha hf hs hg hu hw

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.thirdTrials_spec
#print axioms Reservations.Paper.Fair.Search.thirdTrials_poly
