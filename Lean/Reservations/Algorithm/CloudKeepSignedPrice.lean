import CloudKeepCheckedLive
import CloudKeepSignedBatch
import CloudBlockPhysical
import Reservations.ProposalNextRate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Cost of the signed tour candidates at the actual prescribed tree -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar Review.Initial.Access.LowWalls
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule Bands.Schedules
open DirectedLP ChainWalls Purchase.Offer.Diagram
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 16000
set_option quotPrecheck false
noncomputable section
variable {n : ℕ} {xs : List ℚ} {hx : IsHeldKarpFeasible (edgeVec (n+1) xs)}
    {K T : Finset (Label (n+1))} {rx : RationalData (edgeVec (n+1) xs)}
    {old : Prices (n+1)} {z : ℚ}
local notation "c₀" => divided old z
local notation "result₀" => constructForest (input old,xs)
local notation "s₀" => (result₀).1.2.2.2.2
local notation "data₀" => ((((input c₀,s₀),xs),n),(result₀).2.1)
variable {hs : ((constructForest (input old,xs)).1.2.2.2.2:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
local notation "𝔇" => ProjectionBound.band (realCost c₀) (edgeVec (n+1) xs) s₀ hs
local notation "𝕃" => provided (𝔇) (Near.feasible_gap hx)
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) (Near.feasible_gap hx)
variable {W : Realized (provided (ProjectionBound.band (realCost (divided old z)) (edgeVec (n+1) xs) (constructForest (input old,xs)).1.2.2.2.2 hs) (Near.feasible_gap hx)) T} {hc : Metric (divided old z)} {ht : IsKruskal (-(realCost (divided old z))) K}
    (A : Paid (hx:=hx) hc W rx ht (wirePlan ((((input (divided old z),(constructForest (input old,xs)).1.2.2.2.2),xs),n),(constructForest (input old,xs)).2.1)))
local notation "𝕘" => metric_gap hc
local notation "activeCells" => extraEnabled (𝕃) ((Cheap.plan (𝕃) rx).en rx)
local notation "𝒵" => fundedRequests (𝕃) A.p A.q A.t A.l A.w
local notation "requestsAt" => (𝒵).extraAt ((Cheap.plan (𝕃) rx).pair rx) (Cheap.plan (𝕃) rx).inc
local notation "ratesAt" => rateMap (L:=𝕃) (revisedRate (𝕃) rx)
local notation "raised" => gated 𝕘 (Near.feasible_gap hx) A.C ht (activeCells) (requestsAt) (ratesAt)
local notation "enabled" => enable 𝕘 (Near.feasible_gap hx) A.C ht (activeCells) (raised)
local notation "selected" => pick 𝕘 (Near.feasible_gap hx) A.C ht (activeCells) (raised)
local notation "𝕝" => Grid.Prescription.links (A.C.fullPrescription K) (𝕃) 𝕘 ht

attribute [local irreducible] constructForest wirePlan batch signedTours

def Paid.Purchases (hn₂ : 2 ≤ n+1) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ tab : Retention.Table,
    (∀ t : ℚ, (t:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (t:ℝ) ∉ tab.cuts →
      uniform ≤ (linkPrice (𝕝) tab t + (Column.debit:ℝ)) * 1) ∧
    tab.average ≤ limitedMean 𝕟 A.C (𝕃) 𝕘 ht ht (enabled) (selected) hn₂
      (discounts A.C (𝕃) 𝕣) + ε

theorem Paid.purchases
    (v : Built (𝔇) hx (result₀).2)
    (hn : 3 ≤ n+1) (hl : xs.length = (edgePairs (n+1)).length)
    (norm : (result₀).1.2.2.1 = input c₀)
    (same : v.P = 𝕃)
    (unit : TSPGap.lpCost (realCost c₀) (edgeVec (n+1) xs) = 1)
    (opt : Prim.Optimal old (result₀).1.2.2.2.1 K)
    {sign : Signer} (signs : SignGuarantee sign)
    (floor : Spread.Floor (signedTours sign) old xs z)
    (tie : Flex.FirstMinimum (𝔇)) (ties : Flex.FirstRule (ofBands (𝔇) 𝕟))
    (route : Flex.Convention 𝕟 A.C (portionAt (T:=K) A.C 𝔼 𝕘 ht)
      𝕣 (true,removed (result₀).2.1) (𝕃).removals) :
    A.Purchases (by omega) := by
  let B := Cheap.plan (𝕃) rx
  have valid : rateAllowed (L:=𝕃) (revisedRate (𝕃) rx) :=
    fun i {U} _ => revised_range (𝕃) rx i U
  have ok : FinalCredit A.C (𝕃) (requestsAt) (activeCells) :=
    A.H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far A.far) A.extra A.found
  have eq := rule_executed 𝕘 (Near.feasible_gap hx) A.C ht (B.en rx)
    (requestsAt) (ratesAt) ok (rate_allowed _ valid)
  have e1 : ∀ K' (Q : (𝔇).Region), enabled K' Q.P → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2 := by
    rintro _ Q ⟨R,h,pass⟩
    rw [← h]
    exact pass.1
  have e3 : ∀ K' (Q : (𝔇).Region) i j, selected K' Q i j →
      Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2 := fun _ _ _ _ h => h.1.1
  have beat := signedTours_floor norm floor
  obtain ⟨L,T',W',choice,records,tree,greedy,table,forest,reserved⟩ := v
  change L = 𝕃 at same
  subst L
  let u : Built (𝔇) hx (result₀).2 := ⟨𝕃,T',W',choice,records,tree,greedy,table,forest,reserved⟩
  exact achieved_price hc hx A.C ht u (by omega) (enabled) (selected) solve_exact
    opt.repr tie unit hl rfl A.tree A.lists A.low ties route A.H A.extra A.found A.reverse
    eq e1 e3 signs hc hn one_pos (fun _ => (mul_one _).symm) beat

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.Paid.purchases
