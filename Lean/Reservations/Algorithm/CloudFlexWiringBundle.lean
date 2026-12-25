import CloudFlexWiringTickets
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From site tickets to the common paid covering

The site data and request amounts need no target choices, transfer
capacities, child label order or extension tree. The same output
meets all low, high, dormant and witness requirements.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 3000000
set_option maxRecDepth 9800

def coveredLinks (B : RateBook) (O : List Ticket × List Backbone) :=
  attachAt B (O.1.map alternatives,O.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx

structure Bundle (Z : SiteRequests L) (a : Fin L.m → ℝ) (A : ExtraAttachments L)
    (V : Request Z a A → Ticket) : Prop where
  primary : ∀ j, ForPrimary j (V (.inl (.inl (.inl j))))
  far : ∀ j : FarIndex a, let b := V (.inl (.inl (.inr j))); TicketAt L j.val b (a j.val) ∧ b.2.2.1 = 2
  extra : ∀ j : A.Index, let b := V (.inl (.inr j)); TicketAt L j.val.1 b (A.out j.val.1 j.val.2) ∧ b.2.2.1 = 3 ∧ members (n+1) b.2.2.2 = j.val.2
  dormant : ∀ j : Dormant L, let b := V (.inr j); TicketAt L j.val b 0 ∧ b.2.2.1 = 4

theorem Bundle.attachments {a : Fin L.m → ℝ} {V : Request (𝒵) a (𝒜) → Ticket}
    (hh : Bundle (𝒵) a (𝒜) V)
    {cs xs : List ℚ} {B : List Cluster}
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (hb : Clusters D B) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarDirections L a) (F : Grid.Blocks L)
    {I : List D.Region} {U : D.Region → Backbone} {J : List (Request (𝒵) a (𝒜))}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hu : ∀ R, Layout F R (U R)) (hj : ∀ j, j ∈ J) :
    ∃ (H : (𝒵).Selection) (C : ChildTrees D),
      ReadsTree C (coveredLinks (((n+1),cs,xs),B) (J.map V,I.map U)) ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound L C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C L e) ∧
        (∑ i, Cheap.take L i) ≤ chargedAmount C L X := by
  obtain ⟨H⟩ := counted_selection full hp hq ht hl hw
  have hF : Forms (𝒵) a (𝒜) (alternatives ∘ V) :=
    ⟨fun j => (hh.primary j).offered H,
      fun j => forFar (hh.far j).1 (hh.far j).2,
      fun j => forExtra (Cheap.valid H hq hw) (hh.extra j).1
        (hh.extra j).2.1 (hh.extra j).2.2,
      fun j => forDormant (hh.dormant j).1 (hh.dormant j).2⟩
  simp only [coveredLinks,List.map_map]
  exact hF.attachments hc hx' hb full hp hq ht hl hw ha F hi hall hu hj

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Bundle.attachments
