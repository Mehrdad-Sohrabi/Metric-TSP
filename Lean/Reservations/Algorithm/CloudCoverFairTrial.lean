import CloudCoverFairComparison
import CloudCoverFairIndicate
import CloudCoverFairAmounts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Both decoder outputs are among the candidates.  At least one
attains the entire first-comparison threshold. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

def Encoded (D : System I J A) (row : I → Row) (z : Bits) (y : Mask A) : Prop :=
  ∀ i, (row i).1 ∈ z ↔ y (D.raw i) = 1

variable {Ω : Type} [Fintype Ω] {S : D.SelectiveScan Ω}
    {u : I → ℝ} {t m₀ : J → ℝ}

theorem Reads.trials_spec {solve : JoinSolver} (h : Reads p D e B edge (D.ordinary u r t) m₀ row own)
    (hs : Solves solve) (hg : Cographic G edge D.raw) (hh : D.Distinct) (g : D.Regular)
    (a : S.Allocation) (hl : ShiftBound D a.shifts adjustmentLimit)
    (hu : D.UnmarkedSupport u) (single : D.Single u) (hm : ∀ j, 0 ≤ m₀ j) :
    ∃ z ∈ trials solve (2*errorLimit+3) p, ∃ y : Mask A, Encoded D row z y ∧
      firstThreshold S u r t m₀ ≤ D.val u r t m₀ y := by
  obtain ⟨v,hv,y,he,hf,hp⟩ := sampled_target (B:=B) e hs hg hh g a hl hu single
    h.queries r t m₀ hm (fun v i => amount p v (row i)) (items p)
    (fun v _ => h.signed_items v) (fun v _ => h.amount_eq v)
  let L := select solve (n,items p v)
  have hz (b : Bool) : indicated p v L b ∈ trials solve (2*errorLimit+3) p := by
    refine List.mem_flatMap.mpr ⟨v,?_,?_⟩
    · rw [h.width]; exact hv
    cases b <;> simp only [pair,h.size,L,List.mem_cons,true_or,or_true]
  by_cases yes : firstThreshold S u r t m₀ ≤ D.val u r t m₀ y
  · exact ⟨_,hz false,y,h.recorded v L y he hf false,yes⟩
  exact ⟨_,hz true,mask D v+y,h.recorded v L y he hf true,by linarith only [hp,yes]⟩

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.trials_spec
