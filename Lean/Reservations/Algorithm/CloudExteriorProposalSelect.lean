import CloudExteriorMeasureTime
import CloudExteriorSelection
import CloudExteriorFibre
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Deterministically select a tree and two labels using the proposal
reward. The outcome is certified either by the numerical threshold or
by the corresponding simultaneous repair estimate. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure Paper.Proposals Proposals
open MetricTSP (edgeVec)
open Turing Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 8600
variable {n : ℕ} {counter : Counter} {xs costs : List ℚ} {α : Type}

theorem prefix_sum {R : Type} [AddCommMonoid R] (hn : 2 ≤ n)
    {s : List Bool} (len : s.length ≤ (queries n).length) (f : Outcome n → R) :
    (∑ o : Outcome n, if (prefixEvent n (code o.2.1.val) (code o.2.2.val) s).Holds o.1
      then f o else 0) = ∑ o ∈ fibre decision s, f o := by
  rw [←sum_filter]
  congr 1
  ext o
  simp only [mem_filter,mem_univ,true_and,prefix_iff hn o len]

theorem measured_of_reward (spec : Counts counter) (hn : 2 ≤ n)
    {F : Moment α} {a : α} (r : List Pair → List Bool → Reward)
    (compute : ∀ l s, F ((a,l),s) = evaluatePrefix counter n xs costs l s (r l s))
    (f : Sample n → RootLabel n → RootLabel n → ℝ)
    (ok : ∀ l : List (Edge n), ∀ s, ∀ a b : RootLabel n,
      (r (l.map code) s (code a.val) (code b.val):ℝ) =
       treeMean l (prefixEvent n (code a.val) (code b.val) s) (fun T => f T a b)) :
    Measured counter F a xs (fun T i j =>
      sampleCost (edgeVec (n+1) costs) T i j + 1/2 - f T i j) := by
  intro s len
  rw [compute]
  constructor
  · rw [evaluatePrefix_first spec]
    exact prefix_sum hn len _
  rw [evaluatePrefix_second spec hn _ _ _ _ _ f (ok _ _)]
  exact prefix_sum hn len (fun o => (probability (history (search counter n xs)) xs o:ℝ) *
    (sampleCost (edgeVec (n+1) costs) o.1 o.2.1 o.2.2 + 1/2 - f o.1 o.2.1 o.2.2))

def proposals (counter : Counter) : Ticket → List Bool :=
  select counter Prod.fst (proposalMoment counter)

attribute [local irreducible] proposalMoment encUnary encList encPair encRat encBits
theorem proposals_time (time : ComputableInPolyTime counter counterEnc encIntBin) :
    ComputableInPolyTime (proposals counter) ticketEnc encBits :=
  select_time time (fst inputEnc (encPair (encList encRat) (encList scoredCode)))
    (proposalMoment_time time)

variable {d : Bands (edgeVec (n+1) costs) (edgeVec (n+1) xs)}
    {B : Listing d} {L : List Scored}

theorem measured_proposal (spec : Counts counter) (hn : 2 ≤ n)
    (unit : lpCost (edgeVec (n+1) costs) (edgeVec (n+1) xs) = 1)
    (plan : Planned B) (rep : OnListing B L) :
    Measured counter (proposalMoment counter) ((n,xs),costs,L) xs
      (Proposals.value (edgeVec (n+1) costs) (edgeVec (n+1) xs) B.regions (fun R => R.P)
        B.inner B.parent B.first B.second (fun R => R.price)) := by
  unfold Proposals.value
  rw [unit]
  exact measured_of_reward spec hn (fun l s a b =>
      proposalBonus counter n xs l (prefixEvent n a b s) a b L)
    (fun l s => by unfold proposalMoment; rfl) _ (fun l s a b =>
      proposalBonus_eq spec hn plan rep l (prefixEvent n (code a.val) (code b.val) s) a b)

theorem proposal_result (spec : Counts counter) (hn : 2 ≤ n)
    (hc : IsMetric (edgeVec (n+1) costs))
    (hx : edgeVec (n+1) xs ∈ subtourLP (n+1))
    (unit : lpCost (edgeVec (n+1) costs) (edgeVec (n+1) xs) = 1)
    (plan : Planned B) (rep : OnListing B L)
    (μ : TreeDist n (internal (edgeVec (n+1) xs))) (entropy : IsMaxEntropyLimit μ) :
    let f := Proposals.value (edgeVec (n+1) costs) (edgeVec (n+1) xs)
      B.regions (fun R => R.P) B.inner B.parent B.first B.second (fun R => R.price)
    ∃ o : Outcome n, proposals counter ((n,xs),costs,L) = responses o ∧
      ((∑ R ∈ B.regions, R.price * Proposals.expected hx μ R.P (B.inner R)
          (B.parent R) (B.first R) (B.second R)) ≤ 3 * (3/2-uniform+(Column.precision:ℝ)) ∨
        f o.1 o.2.1 o.2.2 < uniform ∧ TourAt (edgeVec (n+1) costs) (f o.1 o.2.1 o.2.2)) :=
  proposal_alternative (data:=Prod.fst) hn hx rfl spec hc unit plan μ entropy
    (measured_proposal spec hn unit plan rep)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposals_time
#print axioms Reservations.Exterior.Code.proposal_result
