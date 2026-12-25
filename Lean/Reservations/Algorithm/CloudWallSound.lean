import CloudWallTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every issued ticket is sound and each qualifying bid occurs. -/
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


open MetricTSP Paper.Flex
set_option quotPrecheck false
local notation "flow" => amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "allRows" => fun S => S = (D P).live ∨
  ∃ T, S = (liveCell hc hx C ht en P T).live
local notation "discardedRows" => allRows

local notation "names" => DescribesProfile hc hx C ht P

variable {xs : List ℚ} {K : Cells} (data : edgeVec (n+1) xs = x)
    (cells : ∀ W, W ∈ (ProjectionBound.band c x s hs).nodes ↔
      ∃ U ∈ K, members (n+1) U = W)

local notation "scene" => (((n+1),xs),n,K)
local notation "inP" => fun (b : Bundle) q => (((scene),b.1),q)
local notation "uAt" => 𝕦 P
local notation "prepared" => Prepared hc hx C ht en m P
local notation "valid" => Ready hc hx C ht en m P

include cells data

theorem table_prepared {b : Bundle} (h : valid b) :
    prepared (Paper.Proposals.prepare (scene) b) := by
  refine ⟨h.weight,h.region,?_,?_⟩
  · intro t ht'
    obtain ⟨q,hq,issued⟩ := List.mem_flatMap.mp ht'
    obtain ⟨v,w,S,names',rows,high⟩ := h.sound q hq
    obtain ⟨enable,I,_,test,rfl⟩ := (ticket_iff ..).mp issued
    obtain ⟨free,top,le,gap',limits⟩ :=
      (table_enabled hc hx C ht en m P data h names' K).mp enable
    obtain ⟨side,orig,short⟩ := (table_test hc hx C ht en m P data cells h names' I).mp test
    have name := (table_values hc hx C ht en m P data h names' K).2.2
    refine ⟨v,w,members (n+1) I,S,
      ⟨⟨free,top,names'.distinct,side,orig,short,le,gap'⟩,?_⟩,rfl,names'.left,names'.right,name⟩
    rcases limits with ⟨lo,pos,paid⟩|⟨above,mark⟩
    · exact .inl ⟨lo,pos,paid,rows⟩
    exact .inr ⟨by norm_num [Column.y] at above ⊢; exact above,high mark⟩
  intro v w I S fit
  have p := fit.1
  obtain ⟨A,hA,rA⟩ := h.sides p.free p.upperExcess I p.side
  have claim : ∃ q ∈ b.2.2, names v w S q ∧
      ((E P.P ≤ 0.24 ∧ 0 < (priority) v w S ∧
        (P.P ∈ (𝕃).removals → 2 * uAt S v w + E P.P ≤ 𝕀 P.P)) ∨
       ((Column.y:ℝ) < E P.P ∧ q.2.1 = true)) := by
    rcases fit.2 with ⟨lo,pos,paid,rows⟩|⟨hi,cols,rows⟩
    · obtain ⟨q,hq,d⟩ := h.low v w S p.distinct rows
      exact ⟨q,hq,d,.inl ⟨lo,pos,paid⟩⟩
    obtain ⟨q,hq,d,bit⟩ := h.high v w S p.distinct cols rows
    exact ⟨q,hq,d,.inr ⟨hi,bit⟩⟩
  obtain ⟨q,hq,d,ok⟩ := claim
  have valid' := (table_enabled hc hx C ht en m P data h d K).mpr
    ⟨p.free,p.upperExcess,p.upper,p.gap,ok⟩
  have yes : Paper.Proposals.test ((inP) b q) A = true := by
    apply (table_test hc hx C ht en m P data cells h d A).mpr
    rw [rA]
    exact ⟨p.side,p.original,p.short⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨q,hq,(ticket_iff ..).mpr ⟨valid',A,hA,yes,rfl⟩⟩,
    rA,d.left,d.right,(table_values hc hx C ht en m P data h d K).2.2⟩

theorem scan_correct (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (L : List (𝔇).Region) (nd : L.Nodup) (all : ∀ Q, Q ∈ L)
    (r : (𝔇).Region → Bundle)
    (correct : ∀ Q, Ready hc hx C ht en m Q (r Q)) :
    ∃ B rows, BroadListing hc hx C ht en m a B rows ∧
      OnListing B (scan (scene) (L.map r)) := by
  rw [scan,List.map_map]
  exact produced_listing hc hx C ht en m a ok ha L nd all _
    (fun Q => table_prepared hc hx C ht en m Q data cells (correct Q))

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.scan_correct
