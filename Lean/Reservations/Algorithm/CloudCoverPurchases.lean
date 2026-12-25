import CloudCoverChecked
import CloudCoverTrials
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Direct price wrapper for an arbitrary gate and schedule.
The deterministic tournament has only to beat the successful
candidates in this list, in the original price units. -/
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM DirectedLP
set_option maxHeartbeats 3500000
set_option maxRecDepth 15100
set_option quotPrecheck false

def gatedTours (solver : SmallCut.Solver) (sign : Signer) (q : CheckedInput) :=
  let M := q.1.1.1.1.1.1
  trySigns sign ((Prim.cities (normalize M),M.2),gatedResult solver q)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair trySigns gatedResult

theorem gatedTours_poly {solver : SmallCut.Solver} (h : ComputableInPolyTime solver solverEnc SmallCut.ratListEnc)
    {sign : Signer} (hs : SignPoly sign)
    (time : ComputableInPolyTime (fun q : ℕ × Cable.Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary Flex.linksCode) Flex.nodeCode) :
    ComputableInPolyTime (gatedTours solver sign) checkedEnc Flex.nodesCode := by
  have M := (fst programEnc (encList DirectedLP.pairEnc)).fst'.fst'.fst'.fst'.fst'
  have n := Prim.cities_poly.comp (normalize_poly.comp M)
  exact (trySigns_poly hs time).comp ((n.prod M.snd').prod (gatedResult_poly h))

end
noncomputable section
open Finset TSPGap Laminar.HeadTripod RecursiveTSP RecursiveTSP.Price Column
open Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadSite.Access Assembly
open Bands.Region.Schedule
open scoped Classical
open DirectedLP ChainWalls Purchase.Offer.Diagram
variable {n : ℕ} {c : Prices (n+1)} {xs : List ℚ} {s : ℚ}
    {d : Bands (realCost c) (edgeVec (n+1) xs)}
    (hc : Metric c) (hx : IsHeldKarpFeasible (edgeVec (n+1) xs))
    (C : ChildTrees d) {T : Finset (Label (n+1))} (ht : IsKruskal (-(realCost c)) T)
    {b : ShiftMachine.Bundle} (v : Built d hx b)
    {rx : RationalData (edgeVec (n+1) xs)} {P : Flex.Cells}
    {p t l w : Fin v.P.m → ℝ} {q : Fin v.P.m → Piece (n+1) → ℝ}
    {D : Flex.Sides} {mode : Bool}

local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht


variable {es : Edges} (hn₂ : 2 ≤ n+1) (z : ℝ)
  (discount : Finset (Cities (n+1)) → Option ℝ)
variable (enable : RetRule (n+1))
  (pick : (Piece (n+1) → Prop) → (P : d.Region) → Fin P.children.card → Fin P.children.card → Prop)
local notation "𝕨" => Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣 enable
      (pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht) pick
local notation "𝕡" => procChainPool 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z
local notation "𝔻" => headDiag 𝕟 C 𝕘 hn₂ ht 𝕣 (procChainSpec 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z)
local notation "𝕝" => Grid.Prescription.links (C.fullPrescription T) v.P 𝕘 ht
local notation "𝕔" => ChainWalls.bill (T:=T) 𝕟 C v.P 𝕘 ht enable pick
local notation "𝔸" => limitedAmount 𝕟 C v.P 𝕘 ht hn₂ ht 𝕣 (𝕨) (𝕔) discount
local notation "𝔸₀" => (((((input c,s),xs),n),b.1),mode,D,P)


theorem gated_purchase_price {solver : SmallCut.Solver} (hsolver : Exact solver)
    (h : Represents es T.val) (tie : Flex.FirstMinimum d)
    (norm : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (fundedRequests v.P p q t l w) P)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (ok : FinalCredit C v.P ((fundedRequests v.P p q t l w).extraAt
      ((Cheap.plan v.P rx).pair rx) (Cheap.plan v.P rx).inc)
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx)))
    (rule : Checked.rule 𝕘 (Near.feasible_gap hx) C v.P ht
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx))
      ((fundedRequests v.P p q t l w).extraAt ((Cheap.plan v.P rx).pair rx)
        (Cheap.plan v.P rx).inc) = 𝕨)
    (permitted : ∀ z ∈ Set.Ioo (0:ℝ) 1, ∀ U, PrimaryFlow.Permitted
      (headDiag 𝕟 C 𝕘 hn₂ ht 𝕣 (procChainSpec 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z))
      (procChainPool 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z) z U
      (ChainWalls.allowance (edgeVec (n+1) xs) 𝕣 discount z U))
    (e1 : ∀ K' (Q : d.Region), enable K' Q.P → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    (e3 : ∀ K' (Q : d.Region) i j, pick K' Q i j → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    {sign : Signer} (signs : SignGuarantee sign)
    {original : Prices (n+1)} (hd : Metric original) (hn : 3 ≤ n+1)
    {scale y : ℝ} (positive : 0 < scale)
    (units : ∀ e, realCost original e = realCost c e * scale)
    (beat : Beats original y (gatedTours solver sign (𝔸₀,es))) :
    ∀ ε : ℝ, 0 < ε → ∃ tab : Retention.Table,
      (∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
        y ≤ (linkPrice (𝕝) tab z + (Column.debit:ℝ)) * scale) ∧
      tab.average ≤ limitedMean 𝕟 C v.P 𝕘 ht ht enable pick hn₂ discount + ε := by
  intro ε he
  obtain ⟨tab,records,price⟩ := gatedResult_spec hc hx C ht v hn₂ discount enable pick
    hsolver h tie norm hl hs tree pool low ties routing ok rule permitted e1 e3 he
  refine ⟨tab,?_,price⟩
  intro z hz away
  obtain ⟨u,hu,signed⟩ := records z hz away
  simp only [gatedTours,normalize_input,Prim.cities_correct] at beat
  exact signs.price hn hc hd positive units beat hu signed

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.gatedTours_poly
#print axioms Reservations.Paper.Keep.gated_purchase_price
