import CloudWallProfileProgram
import CloudWallSound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Verify that the regional table seen by the scanner is computed from
the same orientation list as the paid hierarchy, and covers every bid. -/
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
local notation "allRows" => fun S => S = (D P).live ∨
  ∃ T, S = (liveCell hc hx C ht en P T).live
local notation "names" => DescribesProfile hc hx C ht P
local notation "maskAt" => Paper.Proposals.Site.mask 𝕟 C 𝕃 hc ht (T:=K₀) en P

variable {xs : List ℚ} {Q : Marks} {links : Volumes} {Y : List InputRow}
    {b : Cluster} {orientation : Bool}
    (data : edgeVec (n+1) xs = x)
    (mark : Marked (provided (ProjectionBound.band c x s hs) hx) en m Q)
    (route : Convention (Nat.succ_pos n) C
        (portionAt (T:=K₀) C (everyEdge (ProjectionBound.band c x s hs) hx) hc ht)
        (Fin.last n) (orientation,Q.1) (provided (ProjectionBound.band c x s hs) hx).removals)
    (rows : Enumerated (Nat.succ_pos n) C (provided (ProjectionBound.band c x s hs) hx)
        hc ht K₀ (Fin.last n) (orientation,Q.1) Y)
    (localData : ClusterFor P b)
local notation "M" => (orientation,Q.1)
local notation "gs" => (n+1,xs)
local notation "audit" => ((((gs),n),M),Q,links,Y)
local notation "ctx" => ((audit),b.2)
local notation "capture" => Paper.Proposals.Site.measure (ctx)
local notation "allProfiles" => Paper.Proposals.Site.profiles (ctx)

include data mark route rows localData

theorem measured_profile {u v : Kid} {U V : Paper.Flex.Cell} (k : Mode)
    (diff : u ≠ v) (hu : members (n+1) U = P.kid u) (hv : members (n+1) V = P.kid v) :
    names u v (maskAt k) (capture (U,V) k) ∧
      ((capture (U,V) k).2.1 = true ↔ (D P).large = {u,v}) := by
  have hz : ∀ A, A ∈ (𝕃).removals ↔ ∃ q ∈ (M).2, members (n+1) q = A :=
    fun A => (mark.removed A).symm
  have src : ∀ A ∈ (𝕃).removals, en A ↔ ∃ q ∈ Q.2.1, members (n+1) q = A :=
    fun A ha => (mark.sources A ha).symm
  refine ⟨⟨diff,hu,hv,?_⟩,paired_iff hz data localData.parent hu hv
    (kidList_of_cluster localData)⟩
  intro A
  obtain ⟨I,f,nd,all,rfl,fr⟩ := rows
  obtain ⟨J,nd',set,eq⟩ := useRows_eq hz localData.parent src route nd all fr k
  change amountAt (n+1)
    (sharesAt (gs) n M b.2.1 U V (useRows (n+1) n M Q.2.1 b.2.1 k (I.map f))) A = _
  rw [eq]
  exact sharesAt_eq data localData.parent hu hv hz nd' set fr A

theorem emitted_profile {q : Profile} (hq : q ∈ allProfiles) :
    ∃ u v S, names u v S q ∧ (allRows) S ∧
      (q.2.1 = true → (D P).large = {u,v} ∧ (allRows) S) := by
  obtain ⟨⟨U,V⟩,hpair,check⟩ := List.mem_flatMap.mp hq
  obtain ⟨hU,hV,ne⟩ := (mem_orders_iff ..).mp hpair
  have kids := kidList_of_cluster localData
  obtain ⟨u,hu⟩ := kids.kids U hU
  obtain ⟨v,hv⟩ := kids.kids V hV
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp check
  have diff : u ≠ v := fun h => ne (hu.trans ((congrArg P.kid h).trans hv.symm))
  have good := measured_profile hc hx C ht en m P (links:=links) data mark route rows localData
    k diff hu hv
  have fromMask : (allRows) (maskAt k) := mask_eq k
  exact ⟨u,v,_,good.1,fromMask,fun bit => ⟨good.2.mp bit,fromMask⟩⟩

theorem covers_profile {u v : Kid} {S : Sets} (diff : u ≠ v) (valid : (allRows) S) :
    ∃ q ∈ allProfiles, names u v S q ∧
      (q.2.1 = true ↔ (D P).large = {u,v}) := by
  have kids := kidList_of_cluster localData
  obtain ⟨U,hU,hu⟩ := kids.covers u
  obtain ⟨V,hV,hv⟩ := kids.covers v
  have rep : ∃ k ∈ modes (n+1), maskAt k = S := mask_covers valid
  obtain ⟨k,hk,rfl⟩ := rep
  have ne : members (n+1) U ≠ members (n+1) V := fun e =>
    diff (P.kid_inj (hu.symm.trans (e.trans hv)))
  exact ⟨_,List.mem_flatMap.mpr ⟨(U,V),(mem_orders_iff ..).mpr ⟨hU,hV,ne⟩,
    List.mem_map.mpr ⟨k,hk,rfl⟩⟩,measured_profile hc hx C ht en m P
      (links:=links) data mark route rows localData k diff hu hv⟩

variable {solver : Paper.SmallCut.Solver}

local notation "completeSides" => ∀ U, 𝕣 ∉ members (n+1) U →
    cutSum x (members (n+1) U) ≤ 4 → ∀ I, Admissible.Side x (members (n+1) U) 𝕣 I →
    ∃ W ∈ Paper.SmallCut.candidates solver (n+1) n U xs, members (n+1) W = I

theorem entry_ready (volume : ListsVolumes C links)
    (ok : Laminar.HeadSite.Access.FinalCredit C (𝕃) m en) (side : completeSides) :
    Ready hc hx C ht en m P (buildEntry solver (audit) b) := by
  refine ⟨localData.price,localData.parent,?_,?_,?_,?_,?_,?_⟩
  · exact (listedIn_iff ..).trans ((mark.removed _).trans (by rw [localData.parent]))
  · intro small removed
    have val := gateAmount_eq mark volume 𝕣 b.2.1
    rw [localData.parent] at val
    refine val.trans ?_
    have nn := (ok P.P removed).1
    by_cases pos : 0 < m P.P
    · exact (ite_eq_left (And.intro removed pos)).trans (ite_eq_left (And.intro pos small)).symm
    have eq := le_antisymm (le_of_not_gt pos) nn
    simp [offered,enlarged,eq]
  · intro free upper I feasible
    have hs := side b.2.1
    rw [localData.parent] at hs
    have cap : cutSum x P.P ≤ 4 := by unfold ex at upper; linarith only [upper]
    exact hs free cap I feasible
  · exact fun _ hq => emitted_profile hc hx C ht en m P data mark route rows localData hq
  · intro u v S diff valid
    obtain ⟨q,hq,descr,_⟩ := covers_profile hc hx C ht en m P
      (links:=links) data mark route rows localData diff valid
    exact ⟨q,hq,descr⟩
  intro u v S diff yes valid
  obtain ⟨q,hq,descr,bit⟩ := covers_profile hc hx C ht en m P
    (links:=links) data mark route rows localData diff valid
  exact ⟨q,hq,descr,bit.mpr yes⟩

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.entry_ready
