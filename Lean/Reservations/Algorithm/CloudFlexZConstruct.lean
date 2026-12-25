import CloudFlexZIdentify
import CloudFlexWiringRawSite
import CloudFlexWiringFinish
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Building all attachment links and ordinary source flags

Only the rational metric and LP vectors, the regions with their
optimized block forests, and the event summaries are inputs. All
request activation tests are computed internally. The covering and
accounting statements hold for any compatible funding choices.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 3000000
set_option maxRecDepth 9800

abbrev Materials := Vectors × List BlockRow × List Evaluation

def construct (W : Materials) :=
  let B := W.2.1.map Prod.fst
  let P := locations W.2.2
  realize (W.1,B) (Measure.entries W.1.1 W.2.2,W.2.1.map (regionData W.1 P))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

local notation "𝒜" => Cheap.plan L rx


theorem construct_spec {a : Fin L.m → ℝ} {G : List Evaluation}
    (hs : Summaries L G) (r : FirstOwner L) (s : FirstSource L)
    {cs xs : List ℚ}
    (hc : edgeVec (n+1) cs = c) (hx' : edgeVec (n+1) xs = x) (full : ∀ R, (L.localPlan R).Full)
    (hp : MediumChoice L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (ha : FarChoice L a) (F : Grid.Blocks L)
    {I : List D.Region} {T : D.Region → BlockRow}
    (hi : I.Nodup) (hall : I.toFinset = univ)
    (hu : ∀ R, BlockRowFor F R (T R)) :
    let out := construct ((n+1,cs,xs),I.map T,G)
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
  obtain ⟨J,E,hj,he,eq⟩ := hs.enumerate
  let P := locations G
  let S := fun j => signedAt P (E j)
  have signs (j : Fin L.m) :=
    (he j).signList_spec ((he j).activeAt hs) hs r s hp hq ht hl hw ha
  have certified : SiteRates (𝒵) a (𝒜) S :=
    ⟨he,fun j => (he j).activeAt hs,fun j => (signs j).1,fun j => (signs j).2.1,
      fun j => (signs j).2.2.1,fun j => (signs j).2.2.2.1,
      fun j => (signs j).2.2.2.2.1,fun j => (signs j).2.2.2.2.2.1,
      fun j => (signs j).2.2.2.2.2.2⟩
  have hb := names_from_blocks hu hall
  have work : ∀ R, Layout F R ((regionData (n+1,cs,xs) P ∘ T) R) :=
    fun R => (hu R).regional hc hx' hs
  have fact := certified.realize_spec hc hx' hb full hp.directions hq ht hl hw ha.1 F hi hall work hj
  simpa only [construct,eq,List.map_map,Function.comp_def,P,S] using fact
end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.construct_spec

