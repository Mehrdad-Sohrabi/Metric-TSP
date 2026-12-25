import CloudFlexWiringProof
import CloudFlexWiringCapacity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Attachment correctness before computing capacities -/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx

structure Forms (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (V : Request Z a A → Choices) : Prop where
  primary : ∀ j, ListsChoices (Z.correctFor j) (Z.mass j) (V (.inl (.inl (.inl j))))
  far : ∀ j, ListsChoices (farEligible j) (a j.val) (V (.inl (.inl (.inr j))))
  extra : ∀ j, ListsChoices (extraEligible j) (A.out j.val.1 j.val.2) (V (.inl (.inr j)))
  dormant : ∀ j, ListsChoices (dormantEligible j) 0 (V (.inr j))

theorem Forms.attachments {a : Fin L.m → ℝ} {V : Request (𝒵) a (𝒜) → Choices}
    (hh : Forms (𝒵) a (𝒜) V)
    {cs xs : List ℚ} {B : List Cluster}
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (hb : Clusters D B) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarDirections L a) (F : Grid.Blocks L)
    {I : List D.Region} {U : D.Region → Backbone} {J : List (Request (𝒵) a (𝒜))}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hu : ∀ R, Layout F R (U R)) (hj : ∀ j, j ∈ J) :
    ∃ (H : (𝒵).Selection) (C : ChildTrees D),
      ReadsTree C (attachAt (((n+1),cs,xs),B) (J.map V,I.map U)) ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound L C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C L e) ∧
        (∑ i, Cheap.take L i) ≤ chargedAmount C L X := by
  have hD : Catalog (𝒵) a (𝒜) (priceDemand (((n+1),cs,xs),B) ∘ V) :=
    ⟨fun j => (hh.primary j).offered hc hx' hb,fun j => (hh.far j).offered hc hx' hb,
      fun j => (hh.extra j).offered hc hx' hb,fun j => (hh.dormant j).offered hc hx' hb⟩
  simp only [attachAt,List.map_map]
  exact hD.attachments full hp hq ht hl hw ha F hi hall hu hj

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Forms.attachments
