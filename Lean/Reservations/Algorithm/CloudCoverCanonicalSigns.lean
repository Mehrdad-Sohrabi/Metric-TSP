import CloudCoverFairSolver
import CloudCoverFairReady
import CloudCoverCanonicalProjection
import CloudCoverCanonicalEvidence
import CloudThirdTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The comparisons give a finite menu. Screening by tour cost is
sufficient, as at least one menu entry reaches the combined bound. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open Turing Turing.MultiTapeTM Flex
open Cover.CycleTree (Physical Live graph embed)
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

abbrev Second := Book → Reduction → Rows
def SecondPoly (f : Second) :=
  ComputableInPolyTime (fun p : Book × Reduction => f p.1 p.2)
    (encPair bookEnc reductionEnc) nodesCode

def candidatesAt (k : ℕ) (make : Book → Reduction) (f : Second) (p : Book) :=
  trials exactSolver k p ++ f p (make p) ++ thirdTrials exactSolver p

def candidates := candidatesAt (2*errorLimit+3)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair trials thirdTrials exactSolver

theorem candidatesAt_poly (k : ℕ) {make : Book → Reduction} {f : Second}
    (hp : ProjectionPoly make) (hf : SecondPoly f) :
    ComputableInPolyTime (candidatesAt k make f) bookEnc nodesCode := by
  have first := trials_poly solver_poly k
  have mid := ComputableInPolyTime.comp hf (id'.prod hp)
  have last := thirdTrials_poly solver_poly
  exact (listAppend nodeCode).comp (((listAppend nodeCode).comp (first.prod mid)).prod last)
theorem candidates_poly {make : Book → Reduction} {f : Second}
    (hp : ProjectionPoly make) (hf : SecondPoly f) :
    ComputableInPolyTime (candidates make f) bookEnc nodesCode :=
  candidatesAt_poly _ hp hf
end

noncomputable section
open scoped Classical

def SecondGuarantee (f : Second) : Prop :=
  ∀ {I J A V : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    [Fintype V] {D : System I J A} {l : I → V × V} [Fintype (Live l)]
    {n m k : ℕ} {B : Layout (graph l) n k} {e : J ≃ Fin m} {p : Book}
    {u : I → ℝ} {r t w : J → ℝ} {row : I → Row} {own : J → Owner},
    Reads p D e B (embed l) (D.ordinary u r t) w row own →
    ∀ (hg : Physical.Evidence D l), (∀ i, D.Below D.n (D.raw i)) →
    D.UnmarkedSupport u → D.Single u → (∀ j, 0 ≤ w j) →
    ∀ {π : Reduction} (P : D.Projection), Reflects π D own P.descend →
    ∀ (a : (P.descend.scan hg.distinct).Allocation),
    (P.descend.scan hg.distinct).SlotCounts a.Z a.gains.numbers →
    ∃ z ∈ f p π, ∃ y : Mask A, Encoded D row z y ∧
      floorPrice a u r t w ≤ D.val u r t w y + reserve u r t w

variable {I J A V : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    [Fintype V] {D : System I J A} {l : I → V × V} [Fintype (Live l)]
    {n m k : ℕ} {B : Layout (graph l) n k} {e : J ≃ Fin m} {p : Book}
    {u : I → ℝ} {r t w : J → ℝ} {row : I → Row} {own : J → Owner}

theorem Reads.candidates_spec {make : Book → Reduction} {f : Second}
    (h : Reads p D e B (embed l) (D.ordinary u r t) w row own)
    (hp : ProjectionMaker make) (hf : SecondGuarantee f)
    (hg : Physical.Evidence D l) (below : ∀ i, D.Below D.n (D.raw i))
    (hu : D.UnmarkedSupport u) (single : D.Single u) (hw : ∀ j, 0 ≤ w j) :
    ∃ z ∈ candidates make f p, ∃ y : Mask A, Encoded D row z y ∧
      Cover.pHat*D.evaluation u r t w (fun _ => 1) ≤ D.val u r t w y := by
  obtain ⟨P,hP,cnts⟩ := hp h hg.actual hg.distinct hg.regular hg.generators below
  obtain ⟨Z,N,T,raw,small⟩ := hg.transfers
  obtain ⟨a,ha,hc⟩ := Physical.identified_allocation hg.distinct hg.regular hg.rest T small P (cnts raw)
  obtain ⟨z₁,h₁,y₁,e₁,c₁⟩ := h.trials_floor solver_exact hg.graphic hg.distinct hg.regular
    a ha hu single hw
  obtain ⟨z₂,h₂,y₂,e₂,c₂⟩ := hf h hg below hu single hw P hP a hc
  obtain ⟨z₃,h₃,y₃,e₃,c₃⟩ := h.thirdTrials_spec solver_exact hg.graphic hg.distinct
    hg.regular.complete below hu hw
  let goal := Cover.pHat*D.evaluation u r t w (fun _ => 1)
  by_cases h₀ : goal ≤ D.val u r t w y₁
  · exact ⟨_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h₁))),_,e₁,h₀⟩
  by_cases h₀' : goal ≤ D.val u r t w y₂
  · exact ⟨_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h₂))),_,e₂,h₀'⟩
  refine ⟨_,List.mem_append.mpr (.inr h₃),_,e₃,?_⟩
  let v := fun y => D.val u r t w y
  let b := max (v y₁) (v y₂)
  have h₁' : v y₁ ≤ max b (v y₃) := (le_max_left _ _).trans (le_max_left _ _)
  have h₂' : v y₂ ≤ max b (v y₃) := (le_max_right _ _).trans (le_max_left _ _)
  have h₃' : v y₃ ≤ max b (v y₃) := le_max_right _ _
  have hit := floor_screen a u r t w (max b (v y₃)) (c₁.trans h₁')
    (c₂.trans (add_le_add_left h₂' _)) (c₃.trans (add_le_add_left h₃' _))
  exact (le_max_iff.mp hit).resolve_left fun h => (le_max_iff.mp h).elim h₀ h₀'

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.candidates_spec
#print axioms Reservations.Paper.Fair.Search.candidates_poly
