import CloudWallProfileCorrect
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The machine's scored rows and the mathematical listing coincide. -/
noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓)
local notation "Gross" => gross_openBill hc hx C ht en m a

local notation "Base" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "Keep" => procKeep x 𝕣 Policy
local notation "Bonus" => fun P => thresholdBonus hc hx C ht en m a P Base
local notation "debt" => regionBalance hc hx C ht en m a
local notation "credit" => fundedAt hc hx C ht en m a
local notation "claimAt" => fun P => δ P - (Gross P - (Bonus) P)
local notation "E" => Grid.excess x
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "𝕦" => Laminar.HeadSite.Access.width 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣
local notation "covered" => thresholdBonus_earns hc hx C ht en m a

local notation "wanted" => middleDue hc hx C ht en m a
local notation "request" => Bid hc hx C ht en m a
local notation "middle" => MiddleBid hc hx C ht en m a
local notation "dataAt" => ProposalData hc hx C ht
local notation "oldLow" => fun P => P ∈ Listing.regions (Old) ∨ 0 < (Bonus) P
local notation "rowData" => Bands.Region (𝔇) → Finset (HeadTripod.Rows C)

open HeadTripod.Middle (regional)

variable (P : (ProjectionBound.band c x s hs).Region)
local notation "Kid" => Fin P.children.card
local notation "Sets" => Finset (HeadTripod.Rows C)
local notation "priority" => fun v w S => Small.uncovered x P.P (P.kid v) (P.kid w) (𝕦 P S v w)
local notation "GrossClaim" => δ P - (Gross P - (Bonus) P)


open Reservations.Paper.Proposals Reservations.Paper.SmallCut
local notation "fits" => Scannable hc hx C ht en m P
local notation "wins" => Strongest hc hx C ht en m P


open MetricTSP Paper.Flex Paper.Proposals.Site
set_option quotPrecheck false

local notation "ℱ" => portionAt (T:=K₀) C 𝔼 hc ht
variable {solver : Paper.SmallCut.Solver}
    {cs xs : List ℚ} {Q : Marks} {orientation : Bool}
    {X : Cells} {catalogue : List Cluster} {branches : Sides}

local notation "completeSides" => ∀ U, 𝕣 ∉ members (n+1) U →
    cutSum x (members (n+1) U) ≤ 4 → ∀ I, Admissible.Side x (members (n+1) U) 𝕣 I →
    ∃ W ∈ Paper.SmallCut.candidates solver (n+1) n U xs, members (n+1) W = I

local notation "instanceData" => ((((n+1,cs,xs),n),Q,orientation),X,catalogue,branches)

theorem produce_correct (cost : edgeVec (n+1) cs = c) (data : edgeVec (n+1) xs = x)
    (hierarchy : Clusters (𝔇) catalogue) (tree : ReadsTree C branches)
    (mark : Marked (𝕃) en m Q) (family : ListsFamily (ofBands (𝔇) 𝕟) X)
    (first : FirstRule (ofBands (𝔇) 𝕟))
    (route : Convention 𝕟 C ℱ 𝕣 (orientation,Q.1) (𝕃).removals)
    (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (side : completeSides) :
    ∃ B rows, BroadListing hc hx C ht en m a B rows ∧
      OnListing B (produce solver (instanceData)) := by
  have hj := (identify_spec hierarchy tree).originals cost data
  have frames := inputs_spec (T:=K₀) (r:=𝕣) (M:=(orientation,Q.1))
    (L:=𝕃) (hc:=hc) (hK:=ht) hj family first
  obtain ⟨I,f,nd,full,eq,labels⟩ := uniqueRecords_spec hierarchy
  unfold produce
  simp only [eq,List.map_map]
  exact scan_correct hc hx C ht en m a data (node_iff hierarchy) ok ha I nd full _
    (fun R => entry_ready hc hx C ht en m R data mark route frames (labels R) hj.volumes ok side)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.produce_correct
