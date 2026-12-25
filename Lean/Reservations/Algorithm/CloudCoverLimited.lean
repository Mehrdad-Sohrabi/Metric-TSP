import CloudCoverVerify
import CloudCoverBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! End-to-end threshold offer. The program takes the same records
for every threshold with the same retained family. Its price proof
is valid at every such threshold. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
open Paper.DirectedLP Paper Paper.SmallCut Paper.Flex MetricTSP
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
variable {n : ℕ} {μ : Prices (n+1)} {x : Vec (n+1)} {d : Bands (realCost μ) x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric (realCost μ)) (ht : IsKruskal (-(realCost μ)) K₀) (hT : IsKruskal (-(realCost μ)) T)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick

variable (z : ℝ) (hn2 : 2 ≤ n+1) (discount : Finset (Cities (n+1)) → Option ℝ)
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "F" => Ret d hn (K) (procKeep_top x (root) (rule) z) (procKeep_single x (root) (rule) z)
local notation "spec" => procChainSpec hn C (E) hc ht hT (root) (rule) z
local notation "pool" => procChainPool hn C (E) hc ht hT (root) (rule) z
local notation "cheap" => procChainPool_cheap hn C (E) hc ht hT (root) (rule) z
local notation "B" => PoolWallWith hn C (E) hc ht (root) (pool)
local notation "diag" => headDiag hn C hc hn2 hT (root) (spec)
local notation "tests" => headTests hn C hc hn2 hT (root) (spec)
local notation "sps" => poolSpsWith hn2 hT (spec) (cheap)

local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "needed" => limitedAmount hn C L hc ht hn2 hT (root) (rule) (fees) discount

local notation "link" => Grid.Prescription.links (C.fullPrescription T) L hc ht
variable {K₁ : Flex.Cells} {cs : List ℚ} {es : Edges} {U : List Route}
  {R₀ : List Flex.Record} {amount : Piece (n+1) → ℝ}

theorem checkout_limited {solve : Solver} (hs : Exact solve)
    (h : Represents es T.val) (hk : ListsFamily F K₁)
    (hu : Routed hn C (por) (root) U)
    (he : edgeVec (n+1) cs = realCost μ) (tie : FirstMinimum d)
    (hr : Flex.Records (T:=T) hn C (por) (root) amount R₀)
    (norm : TSPGap.lpCost (realCost μ) x = 1)
    (permitted : ∀ U, PrimaryFlow.Permitted (diag) (pool) z U (allowance x (root) discount z U))
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (e1 : ∀ K' (P : d.Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : d.Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2)
    {tab : Retention.Table} (dom : needed z ≤ tab.value z) :

    LinkedCover (realCost μ) (link).least
      (ceiling (link) tab z + (2-3*Cover.p)*(∑ i, realCost μ ((link).least i)))
      (linked solve ((((((n+1,n),K₁),cs),U),table μ,es),R₀)) := by
  obtain ⟨m,walls,paid⟩ := support_purchase hn C L hc ht hT enable pick z hn2 discount
    norm permitted hz e1 e3 dom
  exact checkout_spec hs hT h hk hu he tie hc ht L (E) hn2 hr (cheap) walls paid

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.checkout_limited
