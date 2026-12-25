import CloudCoverLimited
import CloudCoverBatch
import CloudCoverSigned
import CloudKeepPrepared
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The list of purchases for a shifted instance is independent of
the fitted cost table. Every real threshold calls for a retained
family present on the finite agenda. -/
namespace Reservations.Paper.Keep
open MetricTSP ShiftMachine Laminar Turing Turing.MultiTapeTM
set_option maxHeartbeats 700000
set_option maxRecDepth 17000
set_option quotPrecheck false
set_option Elab.async false

abbrev GalleryInput := Program × Edges × List (ℚ × Nodes)
abbrev galleryEnc := encPair programEnc (encPair (encList DirectedLP.pairEnc) (encList DirectedLP.pointEnc))

def gallery (solver : SmallCut.Solver) (p : GalleryInput) :=
  DirectedLP.purchases solver ((prepareBatch p.1,p.2.1),p.2.2)

section
open ComputableInPolyTime DirectedLP
attribute [local irreducible] encPair encUnary encList encNat encRat purchases prepareBatch

theorem gallery_poly {solver : SmallCut.Solver}
    (h : ComputableInPolyTime solver DirectedLP.solverEnc SmallCut.ratListEnc) :
    ComputableInPolyTime (gallery solver) galleryEnc (encList linkedEnc) :=
  let z := snd programEnc (encPair (encList DirectedLP.pairEnc) (encList DirectedLP.pointEnc))
  (purchases_poly h).comp (((prepareBatch_poly.comp (fst programEnc
    (encPair (encList DirectedLP.pairEnc) (encList DirectedLP.pointEnc)))).prod z.fst').prod z.snd')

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

theorem gallery_spec {solver : SmallCut.Solver} (hsolver : Exact solver)
    (h : Represents es T.val) (tie : Flex.FirstMinimum d)
    (norm : TSPGap.lpCost (realCost c) (edgeVec (n+1) xs) = 1)
    (hl : xs.length = (edgePairs (n+1)).length)
    (hs : (s:ℝ) = d.u)
    (tree : Flex.ReadsTree C D)
    (pool : Flex.Measure.ListsPool (fundedRequests v.P p q t l w) P)
    (low : LowDirections v.P rx q)
    (ties : Flex.FirstRule (ofBands d 𝕟))
    (routing : Flex.Convention 𝕟 C 𝔽 𝕣 (mode,removed b.1) v.P.removals)
    (agenda : ∃ row ∈ A, ∀ E, E ∈ readFamily (n+1) row.2 ↔
      E ∈ (ofBands d 𝕟).sets ∧ procKeep (edgeVec (n+1) xs) 𝕣 (𝕨) z E)
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (permitted : ∀ U, PrimaryFlow.Permitted (𝔻) (𝕡) z U
      (ChainWalls.allowance (edgeVec (n+1) xs) 𝕣 discount z U))
    (e1 : ∀ K' (Q : d.Region), enable K' Q.P → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    (e3 : ∀ K' (Q : d.Region) i j, pick K' Q i j → Grid.excess (edgeVec (n+1) xs) Q.P ≤ 2)
    {tab : Retention.Table} (dom : (𝔸) z ≤ tab.value z) :
    ∃ out ∈ gallery solver (𝔸₀,es,A), LinkedCover (realCost c) (𝕝).least
      (packetBound (𝕝) tab z) out := by
  obtain ⟨row,mem,good⟩ := agenda
  let arg : Tape := (prepareBatch 𝔸₀,es)
  refine ⟨linked solver (guided arg row),List.mem_map.mpr ⟨row,mem,rfl⟩,?_⟩
  let K := withExtremes (n+1) row.2
  have hk : Flex.ListsFamily (Ret d 𝕟 (procKeep (edgeVec (n+1) xs) 𝕣 (𝕨) z)
      (procKeep_top _ _ _ _) (procKeep_single _ _ _ _)) K := by
    intro E
    exact (Family.mem_restrict _).trans ((good E).symm.trans (extremes_listed row.2 E))
  obtain ⟨flags,sites,eq⟩ := (summaries_of_history hc hx v hs).recognized pool low
  simp only [Fin.val_last] at eq
  have hp (E) : (∃ F ∈ removed b.1, SmallCut.members (n+1) F = E) ↔ E ∈ v.P.removals := by
    simp only [SmallCut.members_decode,removed_iff v.records]
  have marked := sites.marked hp
  have rows := Flex.assemble_spec (prices_correct hc) rfl (hierarchy_clusters hc hs)
    tree marked (hierarchy_cells 𝕟 hc hs) ties routing
  have hu := Flex.channelsOf_spec (prices_correct hc) rfl (hierarchy_clusters hc hs)
    tree marked (hierarchy_cells 𝕟 hc hs) ties routing
  simp only [guided,arg,prepareBatch,inputs,normalize_input,Prim.cities_correct,Fin.val_last,eq]
  exact checkout_limited 𝕟 C v.P 𝕘 ht ht enable pick z hn₂ discount hsolver
    h hk hu (prices_correct hc) tie rows norm permitted hz e1 e3 dom

end
end Reservations.Paper.Keep
#print axioms Reservations.Paper.Keep.gallery_poly
#print axioms Reservations.Paper.Keep.gallery_spec
