import CloudFlexWiringMenu
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Correctness of the simultaneous attachment pass

The physical contacts realizing each credit are edges of the same
computed covering that is used by the subsequent retention pass.
The hypothesis on the menus concerns admissible endpoints and their
capacities, irrespective of which destination is selected.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open Assembly.Cheap SmallCut Flex
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx

theorem Catalog.attachments {a : Fin L.m → ℝ} {V : Request (𝒵) a (𝒜) → Demand}
    (hh : Catalog (𝒵) a (𝒜) V) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumDirections L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarDirections L a) (F : Grid.Blocks L)
    {I : List D.Region} {U : D.Region → Backbone} {J : List (Request (𝒵) a (𝒜))}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hu : ∀ R, Layout F R (U R)) (hj : ∀ j, j ∈ J) :
    ∃ (H : (𝒵).Selection) (C : ChildTrees D),
      ReadsTree C (attach (n+1) (J.map V,I.map U)) ∧
      H.LowAdditional C ((𝒜).far a) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx) ∧
      pairFound L C ((𝒜).en rx) ((𝒜).pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      (∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j)) ∧
      ∃ X : Finset C.Edge, Disjoint X E.credited ∧ (∀ e ∈ X, CreditEdge C L e) ∧
        (∑ i, Cheap.take L i) ≤ chargedAmount C L X := by
  have chosen := counted_selection full hp hq ht hl hw
  obtain ⟨H,W,B,hB⟩ := hh.place chosen (fun H => far_compatible H ht hw ha)
    (fun H => Cheap.valid H hq hw) (fun H => Cheap.vacant H _ hq hw)
  let P := W.plan (far_compatible H ht hw ha) (Cheap.valid H hq hw)
  have vacant : Cheap.Vacant P := Cheap.vacant H (far_compatible H ht hw ha) hq hw
  let raw := fun R => insertContacts (assignAll (J.map V)) (U R)
  have hraw : ∀ R, RegionLog (B.expand P vacant) F R (raw R) :=
    fun R => (hu R).install hB hj
  obtain ⟨C,hs,hr,hc,hm,⟨G⟩⟩ := linksFrom_spec hi hall hraw
  let E₀ := B.restrict P vacant G
  let E := Destinations.primary E₀
  have hA := Cheap.valid H hq hw
  have hpair := hA.covered (far_compatible H ht hw ha) hl hw
    (C:=C) (fun k h => hm k (B.preserves P vacant k h))
  refine ⟨H,C,?_,Destinations.allowance rx E₀,hpair,hr,hc,E,
    E.credited_valid,H.fixed_eq E,H.actual_portion E,Dormancy.bonusSet G,?_,
    Dormancy.valid_bonusSet G,Dormancy.extra_charge G⟩
  · simpa only [attach,List.map_map,raw,Function.comp_def] using hs
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨j,_,rfl⟩ := mem_image.mp he
  obtain ⟨k,_,hk⟩ := mem_image.mp hf
  have heq : G.edge (.inl (.inl (.inl k))) = G.edge (.inr j) := hk
  exact Sum.inl_ne_inr (G.edge_injective heq)

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Catalog.attachments
