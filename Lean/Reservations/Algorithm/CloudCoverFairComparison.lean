import CloudCoverFairTarget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The finite sampler followed by the signed join achieves the
first benchmark for the selective second-comparison rule. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 11000

variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] [Fintype Ω] {S : D.SelectiveScan Ω} {u : I → ℝ}

variable {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ}
    {B : Layout G n l} {L : Rows} (e : J ≃ Fin m)

theorem sampled_target {solve : JoinSolver} (hs : Solves solve)
    (hg : Cographic G edge D.raw) (hh : D.Distinct) (g : D.Regular)
    (a : S.Allocation) (hl : ShiftBound D a.shifts adjustmentLimit)
    (hu : D.UnmarkedSupport u) (hsingle : D.Single u) (q : ListsQueries D e L)
    (r t w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (d : Bits → I → ℚ) (M : Bits → List Item)
    (hM : ∀ v ∈ sample (D.n+m) L (2*errorLimit+3), Lists (M v) (B.item (fun a => d v (edge a))))
    (hd : ∀ v ∈ sample (D.n+m) L (2*errorLimit+3), ∀ i, let s := orientation D.n e v
      let x := mask D v
      (d v i:ℝ) = maskedWeight D.raw x (D.ordinary u r t) i +
        collect (D.pos s) (maskedWeight D.mark x w) i -
        collect (D.neg s) (maskedWeight D.mark x w) i) :
    ∃ v ∈ sample (D.n+m) L (2*errorLimit+3), ∃ y : Mask A,
      (∀ a, y (D.raw (edge a)) = 1 ↔ a ∈ B.picked (select solve (n,M v))) ∧
      (∀ i, (∀ a, edge a ≠ i) → (y (D.raw i) = 1 ↔ 0 < d v i)) ∧
      firstThreshold S u r t w ≤
        (D.val u r t w y + D.val u r t w (mask D v+y))/2 := by
  obtain ⟨Q,hQ,hk,price⟩ := panel_target hh g a hl u r t w hu hsingle hw
  obtain ⟨v,hv,y,hy,hz,hp⟩ := sampled_join (B:=B) e hs hg hQ hh g hu hk q r t w hw d M hM hd
  exact ⟨v,hv,y,hy,hz,price.trans hp⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.sampled_target
