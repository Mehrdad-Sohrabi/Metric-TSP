import CloudKeepCheckedWire
import CloudCoverPurchases
import Reservations.CloudRestorePermit
import Reservations.SiteExtraAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing signed cover candidates from a trace and spanning tree -/
namespace Reservations.Paper.Keep.Checked
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM DirectedLP
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option quotPrecheck false

abbrev CandidateInput := (SweepRoot × Layout) × Edges
abbrev candidateEnc := encPair runEnc (encList DirectedLP.pairEnc)

def programFor (p : CandidateInput) : CheckedInput :=
  (completeProgram p.1 true,p.2)

def achieved (solver : SmallCut.Solver) (p : CandidateInput) :=
  gatedResult solver (programFor p)

def achievedTours (solver : SmallCut.Solver) (sign : Signer) (p : CandidateInput) :=
  gatedTours solver sign (programFor p)

section
attribute [local irreducible] encUnary encNat encRat encList encPair gatedResult gatedTours completeProgram
open ComputableInPolyTime

theorem programFor_poly : ComputableInPolyTime programFor candidateEnc checkedEnc :=
  ((completeProgram_poly true).comp (fst runEnc (encList DirectedLP.pairEnc))).prod
    (snd runEnc (encList DirectedLP.pairEnc))

theorem achieved_poly {solver : SmallCut.Solver}
    (h : ComputableInPolyTime solver solverEnc SmallCut.ratListEnc) :
    ComputableInPolyTime (achieved solver) candidateEnc (encList groupedEnc) :=
  by
    unfold achieved
    have price := (gatedResult_poly h).comp programFor_poly
    exact price

theorem achievedTours_poly {solver : SmallCut.Solver}
    (h : ComputableInPolyTime solver solverEnc SmallCut.ratListEnc)
    {sign : Signer} (hs : SignPoly sign)
    (time : ComputableInPolyTime (fun q : ℕ × Cable.Rows => MetricTSP.eulerShortcut q.1 q.2)
      (encPair encUnary Flex.linksCode) Flex.nodeCode) :
    ComputableInPolyTime (achievedTours solver sign) candidateEnc Flex.nodesCode :=
  by
    unfold achievedTours
    have t := (gatedTours_poly h hs time).comp programFor_poly
    exact t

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
    {far : Fin v.P.m → ℝ}
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d (Near.feasible_gap hx)
local notation "𝕘" => metric_gap hc
local notation "𝔽" => portionAt (T:=T) C 𝔼 𝕘 ht


variable {es : Edges} (hn₂ : 2 ≤ n+1) (z : ℝ)
variable (enable : RetRule (n+1))
  (pick : (Piece (n+1) → Prop) → (P : d.Region) → Fin P.children.card → Fin P.children.card → Prop)
local notation "𝕨" => Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣 enable
      (pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht) pick
local notation "𝕡" => procChainPool 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z
local notation "𝔻" => headDiag 𝕟 C 𝕘 hn₂ ht 𝕣 (procChainSpec 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z)
local notation "𝕝" => Grid.Prescription.links (C.fullPrescription T) v.P 𝕘 ht
local notation "𝕔" => ChainWalls.bill (T:=T) 𝕟 C v.P 𝕘 ht enable pick
local notation "rawInput" => ((((input c,s),xs),n),b.1)
local notation "𝒵" => fundedRequests v.P p q t l w
local notation "𝒜" => Cheap.plan v.P rx

private theorem program_eq (a : SweepRoot × Layout) :
    completeProgram a true = (a,true,(wirePlan a).1,(wirePlan a).2) := by
  unfold completeProgram
  cases wirePlan a
  rfl

attribute [local irreducible] completeProgram wirePlan gatedTours

theorem achieved_price {solver : SmallCut.Solver} (hsolver : Exact solver)
    (h : Represents es T.val) (tie : Flex.FirstMinimum d)
    (norm : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C (wirePlan (rawInput)).1)
    (pool : Flex.Measure.ListsPool (𝒵) (wirePlan (rawInput)).2)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (true,removed b.1) v.P.removals)
    (H : (𝒵).Selection)
    (ha : H.LowAdditional C ((𝒜).far far) (𝒜).inc ((𝒜).en rx) ((𝒜).pair rx))
    (hp : pairFound v.P C ((𝒜).en rx) ((𝒜).pair rx))
    (rev : ReverseCover v.P C)
    (rule : Checked.rule 𝕘 (Near.feasible_gap hx) C v.P ht
      (extraEnabled v.P ((Cheap.plan v.P rx).en rx))
      ((fundedRequests v.P p q t l w).extraAt ((Cheap.plan v.P rx).pair rx)
        (Cheap.plan v.P rx).inc) = 𝕨)
    (e1 : ∀ K' (Q : d.Region), enable K' Q.P → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    (e3 : ∀ K' (Q : d.Region) i j, pick K' Q i j → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    {sign : Signer} (signs : SignGuarantee sign)
    {original : Prices (n+1)} (hd : Metric original) (hn : 3 ≤ n+1)
    {scale y : ℝ} (positive : 0 < scale)
    (units : ∀ e, realCost original e = realCost c e * scale)
    (beat : Beats original y (achievedTours solver sign ((rawInput),es))) :
    ∀ ε : ℝ, 0 < ε → ∃ tab : Retention.Table,
      (∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
        y ≤ (linkPrice (𝕝) tab z + (Column.debit:ℝ)) * scale) ∧
      tab.average ≤ limitedMean 𝕟 C v.P 𝕘 ht ht enable pick hn₂ (discounts C v.P 𝕣) + ε := by
  let B := Cheap.plan v.P rx
  have ok := H.extra_valid (B.en rx) (B.pair rx) B.inc (B.far far) ha hp
  rw [achievedTours,programFor,program_eq] at beat
  exact gated_purchase_price hc hx C ht v hn₂ (discounts C v.P 𝕣) enable pick
    hsolver h tie norm hl hs tree pool low ties routing
    ok rule (fun z _ => discounts_valid 𝕟 C 𝕘 ht hn₂ ht 𝕣 v.P rev (𝕨) z)
    e1 e3 signs hd hn positive units beat

end
end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.achievedTours_poly
#print axioms Reservations.Paper.Keep.Checked.achieved_price
