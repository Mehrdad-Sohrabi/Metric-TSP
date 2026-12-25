import CloudCoverGallery
import CloudCoverGroupedTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! End-to-end guarantee on the finite list of grouped displays.
The table and all real-valued costs occur only in the proof. Each
rational threshold away from the cuts has an occurrence in the list
priced at that threshold, and the same list works for all of them. -/
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM DirectedLP
set_option maxHeartbeats 5500000
set_option maxRecDepth 17000
set_option quotPrecheck false

def result (solver : SmallCut.Solver) (p : GalleryInput) :=
  (gallery solver p).map grouped

theorem result_poly {solver : SmallCut.Solver}
    (h : ComputableInPolyTime solver solverEnc SmallCut.ratListEnc) :
    ComputableInPolyTime (result solver) galleryEnc (encList groupedEnc) :=
  (ComputableInPolyTime.map grouped_time).comp (gallery_poly h)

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
variable {A : List (ℚ × Nodes)} (enable : RetRule (n+1))
  (pick : (Piece (n+1) → Prop) → (P : d.Region) → Fin P.children.card → Fin P.children.card → Prop)
local notation "𝕨" => Witness.rule (T:=T) 𝕟 C 𝔼 𝕘 ht 𝕣 enable
      (pairOnCut (T:=T) 𝕟 C v.P 𝕘 ht) pick
local notation "𝕡" => procChainPool 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z
local notation "𝔻" => headDiag 𝕟 C 𝕘 hn₂ ht 𝕣 (procChainSpec 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z)
local notation "𝕝" => Grid.Prescription.links (C.fullPrescription T) v.P 𝕘 ht
local notation "𝕔" => ChainWalls.bill (T:=T) 𝕟 C v.P 𝕘 ht enable pick
local notation "𝔸" => limitedAmount 𝕟 C v.P 𝕘 ht hn₂ ht 𝕣 (𝕨) (𝕔) discount
local notation "𝔸₀" => (((((input c,s),xs),n),b.1),mode,D,P)


theorem result_spec {solver : SmallCut.Solver} (hsolver : Exact solver)
    (h : Represents es T.val) (tie : Flex.FirstMinimum d)
    (norm : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (fundedRequests v.P p q t l w) P)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (agenda : ∀ z ∈ Set.Ioo (0:ℝ) 1, ∃ row ∈ A, ∀ E, E ∈ readFamily (n+1) row.2 ↔
      E ∈ (ofBands d 𝕟).sets ∧ procKeep (edgeVec (n+1) xs) 𝕣 (𝕨) z E)
    (permitted : ∀ z ∈ Set.Ioo (0:ℝ) 1, ∀ U, PrimaryFlow.Permitted
      (headDiag 𝕟 C 𝕘 hn₂ ht 𝕣 (procChainSpec 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z))
      (procChainPool 𝕟 C 𝔼 𝕘 ht ht 𝕣 (𝕨) z) z U
      (ChainWalls.allowance (edgeVec (n+1) xs) 𝕣 discount z U))
    (e1 : ∀ K' (Q : d.Region), enable K' Q.P → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    (e3 : ∀ K' (Q : d.Region) i j, pick K' Q i j → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
        ∃ u ∈ result solver (𝔸₀,es,A),
          SignedGroups (realCost c) (𝕝).least (linkPrice (𝕝) tab z) u) ∧
      tab.average ≤ limitedMean 𝕟 C v.P 𝕘 ht ht enable pick hn₂ discount + ε := by
  have pos := bill_nn (T:=T) 𝕟 C v.P 𝕘 ht enable pick
  have hg := limited_integrable 𝕟 C v.P 𝕘 ht hn₂ ht 𝕣 (𝕨) (𝕔) discount pos
  obtain ⟨lb,lowBound⟩ := limited_lower 𝕟 C v.P 𝕘 ht hn₂ ht 𝕣 (𝕨) (𝕔) discount pos
  obtain ⟨tab,dom,price⟩ := Retention.Table.exists_fit_le (𝔸)
    (keepBreaks (edgeVec (n+1) xs) 𝕣) lb lowBound
    (limited_falls 𝕟 C v.P 𝕘 ht hn₂ ht 𝕣 (𝕨) (𝕔) discount)
    (𝔸) hg (fun _ _ => le_rfl) he
  refine ⟨tab,?_,price⟩
  intro z hz _
  obtain ⟨o,mem,cert⟩ := gallery_spec hc hx C ht v hn₂ z discount enable pick hsolver h tie norm
    hl hs tree pool low ties routing (agenda _ hz) hz (permitted _ hz) e1 e3 (dom z ⟨hz.1,hz.2.le⟩)
  exact ⟨grouped o,List.mem_map.mpr ⟨o,mem,rfl⟩,
    cert.signedGroups ((𝕝).ledger.upper 𝕘 norm ht)
      (packetBound_le (a:=𝕝) norm (Set.Ioo_subset_Icc_self hz))⟩

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.result_poly
#print axioms Reservations.Paper.Keep.result_spec
