import CloudFlexWiringSigns
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Common attachment program and retention inputs

The site descriptors are independent of the covering. Their list
may follow any order and may contain duplicates. A single traversal
returns both the paid tree edge list and all regular source flags.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 3000000
set_option maxRecDepth 9800

def realize (B : RateBook) (O : List Measure.Entry × List Backbone) :=
  (coveredLinks B (O.1.flatMap dispatch,O.2),poolList O.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx

theorem SiteRates.realize_spec {a : Fin L.m → ℝ} {S : Fin L.m → Measure.Entry}
    (hh : SiteRates (𝒵) a (𝒜) S)
    {cs xs : List ℚ} {B : List Cluster}
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (hb : Clusters D B) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarDirections L a) (F : Grid.Blocks L)
    {I : List D.Region} {U : D.Region → Backbone} {J : List (Fin L.m)}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hu : ∀ R, Layout F R (U R)) (hj : ∀ j, j ∈ J) :
    let out := realize (((n+1),cs,xs),B) (J.map S,I.map U)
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
  obtain ⟨H⟩ := counted_selection full hp hq ht hl hw
  have valid := Cheap.valid H hq hw
  refine ⟨fun _ _ h => hh.sign_iff hj valid h,?_⟩
  simp only [realize,hh.dispatch_eq J]
  exact (hh.bundle valid).attachments hc hx' hb full hp hq ht hl hw ha F hi hall hu
    (SiteRates.rows_full hj valid)

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.SiteRates.realize_spec
