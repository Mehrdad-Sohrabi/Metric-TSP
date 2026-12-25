import Reservations.CloudWallRegion
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An active direction reaches the current wall before its initial
cutoff even when its ties are broken differently in the two chains. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (r : HeadTripod.Rows C)
local notation "rt" => Fin.last n
local notation "edges" => everyEdge d hx
local notation "M" => shares C (edges) hc ht (T:=T) (rt)
local notation "W" => siteWeights C L hc ht (T:=T) (rt)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "node" => cellOf hn C (W) (Prod.fst r) (Prod.snd r)
local notation "capAt" => cutoffOf hn C (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "lostAt" => stepLoss hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "sp" => arrival hc d.u
local notation "localP" => birth hc d.u
local notation "initN" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn

variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (edges) hc ht (rt) enable (other) pick
local notation "K" => procKeep x (rt) (rule) z
local notation "Ws" => procWalls x (rt) (rule) z
local notation "init" => initKeep x (rt) (Retention.eta z)
local notation "X" => siteHead (T:=T) hn C L hc ht enable pick z r
local notation "refP" => referencePremium (T:=T) hn C L hc ht enable pick z r
local notation "rawP" => terminalPremium (T:=T) hn C L hc ht enable pick z r
local notation "steps" => chainCharge (T:=T) hn C L hc ht r (binary z)
local notation "chg" => switchRow hn C L hc ht (T:=T) (rt) z (Prod.fst r) (Prod.snd r)


local notation "raw" => cellOf hn C (M) (Prod.fst r) (Prod.snd r)
local notation "hit" => terminalShare hn C (hx:=hx) hc ht (T:=T) (rt) (rule) z r
local notation "dst" => landing (T:=T) hn C L hc ht enable pick z r
local notation "value" => pricedMass (T:=T) C hc ht (hx:=hx) r z
local notation "mass" => M (Prod.fst r) (Prod.snd r)
local notation "seen" => exposed (T:=T) hn C L hc ht r enable pick
local notation "common" => shared (T:=T) hn C L hc ht r enable pick z

variable (P : d.Region)
local notation "part" => bankUnit (T:=T) hn C L hc ht r enable pick
local notation "bank" => bankRow (T:=T) hn C L hc ht r enable pick
local notation "region" => regionNode hn


theorem active_cutoff (wall : P.P ∈ Ws)
    (active : r ∈ HeadTripod.active (T:=T) hn C (edges) hc ht (rt) (K) P)
    (i : ℕ) (live : ¬ Cleared C (rt) r.1) (hitP : node i = region P) : z < capAt i := by
  let f := paidWeights C (portionAt (T:=T) C (edges) hc ht) (rt) r.1
  let p := starOf hn (keep:=aboveKeep (K) P.P) (paidAdj C r.1) f (rt) r.2
  have p_eq : p = region P := Subtype.ext (mem_filter.mp active).2
  apply lt_chainMin
  intro j hj
  refine not_initKeep_lt ?_ (reached_free hn C (W) (rt) r.1 r.2 live j)
  have sub : p ≤ node j := by
    rw [p_eq,← hitP]
    exact Family.freeSeq_mono (initN) hj
  rcases sub.eq_or_lt with eq|lt
  · rw [← eq,p_eq]
    exact (mem_specialCells.mp wall).2
  have off : ¬ aboveKeep (K) P.P (node j).val := by
    unfold p starOf at lt
    exact Family.chain_between (aboveKeep_single (K) P.P) _ _ lt
      (Family.freeSeq_le (initN) j)
  have strict : P.P ⊂ (node j).val := by
    rw [p_eq] at lt
    exact (sched).lt_iff.mp lt
  intro initAt
  exact off ((aboveKeep_above P.upper.nonempty strict).mpr
    ((retProc_unfold _ _ _).mpr (.inl initAt)))

variable (A B : Piece (n+1) → Prop)
local notation "rows" => HeadTripod.active (T:=T) hn C (edges) hc ht (rt)
local notation "intervalA" => aboveKeep A P.P
local notation "intervalB" => aboveKeep B P.P
local notation "links" => portionAt (T:=T) C (edges) hc ht
local notation "assigned" => HeadTripod.Witness.amount (T:=T) hn C (edges) hc ht (rt)
local notation "pieces" => flexDirs hn C (links) (rt)
local notation "full" => flexTotal hn C (links) (rt)
variable (u v : Fin P.children.card)

theorem flex_monotone (h : rows A P ⊆ rows B P) :
    pieces (intervalA) P.P P u v ⊆ pieces (intervalB) P.P P u v := by
  intro i hi
  obtain ⟨mem,atP,flex⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,(mem_filter.mp (h (mem_filter.mpr ⟨mem,atP⟩))).2,flex⟩

theorem amount_monotone (h : rows A P ⊆ rows B P) (I : Piece (n+1)) :
    assigned (intervalA) P u v I ≤ assigned (intervalB) P u v I := by
  unfold HeadTripod.Witness.amount flexIn
  refine sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (flex_monotone (T:=T) (hx:=hx) hn C hc ht P A B u v h)) ?_
  intro i _ _
  exact massIn_nonneg (paidAdj C i.1)
    (commonW_nonneg (T:=T) C (edges) hc ht (rt) i.1) (rt) i.2 _

theorem total_monotone (h : rows A P ⊆ rows B P) :
    full (intervalA) P.P P u v ≤ full (intervalB) P.P P u v := by
  unfold flexTotal
  refine sum_le_sum_of_subset_of_nonneg
    (flex_monotone (T:=T) (hx:=hx) hn C hc ht P A B u v h) ?_
  intro i _ _
  exact massIn_nonneg (paidAdj C i.1)
    (commonW_nonneg (T:=T) C (edges) hc ht (rt) i.1) (rt) i.2 _

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.active_cutoff
#print axioms Reservations.Laminar.ChainWalls.Pruned.amount_monotone

