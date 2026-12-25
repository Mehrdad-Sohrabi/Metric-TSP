import CloudFlexBOptimize
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Physical attachment program from a raw schedule -/
namespace Reservations.Paper.Basis
open Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 3000000
set_option maxRecDepth 9800

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx


theorem wire_spec {a : Fin L.m → ℝ} {B : List Cluster} {K : Cells} {A : List Logged}
    (hb : Clusters D B)
    (hk : ∀ U, (∃ D ∈ K, members (n+1) D = U) ↔ U ∈ L.removals)
    (hsound : ∀ e ∈ A, ∃ i, extract (n+1) e = L.step i)
    (hall : ∀ i, ∃ e ∈ A, extract (n+1) e = L.step i)
    (r : FirstOwner L) (s : FirstSource L)
    {cs xs : List ℚ}
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumChoice L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarChoice L a) :
    let out := wire (((n+1,cs,xs),K,B),A)
    ∃ F : Grid.Blocks L, (∀ R, Optimal (L.localPlan R) (F R)) ∧
    (∀ i W, W ∈ (L.step i).ends →
      ((∃ E ∈ out.2, members (n+1) E = W) ↔ 0 < (𝒵).pool i W)) ∧
    ∃ (H : (𝒵).Selection) (C : ChildTrees D),
      ReadsTree C out.1 ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound L C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C L e) ∧
        (∑ i, Cheap.take L i) ≤ chargedAmount C L X := by
  obtain ⟨F,I,T,G,paid,nd,all,rows,hs,eq⟩ := optimize_spec hb hc hx' hk hsound hall
  rw [wire,eq]
  exact ⟨F,paid,construct_spec hs r s hc hx' full hp hq ht hl hw ha F nd all rows⟩

end
end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.wire_spec

