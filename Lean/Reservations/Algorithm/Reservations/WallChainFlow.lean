import Reservations.WallChainSkip
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The revised flow bound uses the original children and
the same pair of threshold conditions. A given link can bring
positive continuation into the region from at most one side. -/

noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 1800000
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

local notation "lostStep" => lost hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "used" => spent hn C L hc ht (T:=T) (rt) r
local notation "gap" => skipped hc d.u
local notation "share" => fun i => M (Prod.fst r) (Prod.snd r) (Subtype.val (node i))

local notation "carry" => onward (T:=T) hn C L hc ht r
local notation "Y" => localMass hn C (edges) hc ht (T:=T) (W) (rt)
local notation "oldLoss" => reachedLoss hn C (edges) hc ht (T:=T) (W) (rt)
local notation "extraPrice" => schedCost (T:=T) hn C L hc ht
local notation "nrows" => Fin (Fintype.card C.Edge)

local notation "Q" => augmented (T:=T) hn C L hc ht
local notation "arrive" => augmentedRow (T:=T) hn C L hc ht r
local notation "drop" => drops hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "Hd" => linkOut C (edges) hc ht (T:=T)
local notation "F" => Child.distribution
local notation "E" => Grid.excess x
local notation "prefers" => site_prefers C L hc ht (T:=T) (rt)

variable (en : Piece (n+1) → Prop)
local notation "holdRow" => fun q => preserve C L q en
local notation "entered" => enters hn C (edges) hc ht (T:=T) (W) (rt)
local notation "arrivals" => augmentedRow (T:=T) hn C L hc ht
local notation "adjExtra" => paidExtra (T:=T) hn C L hc ht en

local notation "Qr" => routedRow (T:=T) hn C L hc ht r en
local notation "Qa" => adjusted (T:=T) hn C L hc ht en
local notation "rtReturn" => HeadSite.Access.routedReturn (T:=T) hn C L hc ht (rt) en
open HeadPole

variable (P : d.Region)
local notation "A" => regionNode hn P

def flowLimit (j : Fin (Fintype.card C.Edge)) :=
  ∑ V ∈ (L.localPlan P).final, Hd j P.P V * F (min (E P.P) (E V))

local notation "limit" => flowLimit (T:=T) C L hc ht P

theorem flowLimit_nn (j : Fin (Fintype.card C.Edge)) : 0 ≤ limit j :=
  sum_nonneg fun V hV => mul_nonneg (linkOut_nonneg C (edges) hc ht j _ _)
    (chance_nn (hx:=hx) P V ((L.localPlan P).final_sub hV))

theorem augmented_exit (live : ¬ Cleared C (rt) r.1) :
    arrive (A) - drop (A) ≤ if ∃ i ∈ range size, node i = (A) then limit r.1 else 0 := by
  unfold augmentedRow drops
  change (∑ i ∈ range size, if node i = (A) then lostStep i + carry i else 0) -
    (∑ i ∈ range size, if node i = (A) then lostStep i else 0) ≤ _
  rw [← sum_sub_distrib]
  split
  swap
  · rename_i off
    refine le_of_eq (sum_eq_zero fun i hi => ?_)
    have h : node i ≠ (A) := fun hit => off ⟨i,hi,hit⟩
    simp [h]
  rename_i done
  obtain ⟨i,hi,hit⟩ := done
  have eq : (node i).val = P.P := congrArg Subtype.val hit
  have hf := stays_final hn C L (W) r.1 r.2 P prefers eq
  rw [sum_eq_single_of_mem i hi]
  · simp only [if_pos hit,add_sub_cancel_left]
    have h := onward_cap (T:=T) hn C L hc ht r live i
    rw [eq] at h
    refine h.trans ?_
    exact single_le_sum (f:=fun V => Hd r.1 P.P V * F (min (E P.P) (E V)))
      (fun V hv => mul_nonneg (linkOut_nonneg C (edges) hc ht r.1 _ _)
        (chance_nn (hx:=hx) P V ((L.localPlan P).final_sub hv))) hf
  intro k _ hk
  have ne : node k ≠ (A) := by
    intro h
    have hch : ((sched).children (node i)).Nonempty := by
      rw [hit]
      exact region_children hn P _ ((L.localPlan P).final_sub hf)
    exact hk (Family.freeSeq_inj hch (h.trans hit.symm))
  simp [ne]

theorem augmented_link (j : Fin (Fintype.card C.Edge)) (live : ¬ Cleared C (rt) j) :
    (∑ b : Bool, (arrivals (j,b) (A) -
      drops hn C (edges) hc ht (T:=T) (W) (rt) j b (A))) ≤ limit j := by
  refine (sum_le_sum fun b _ => augmented_exit (T:=T) hn C L hc ht (j,b) P live).trans ?_
  rw [Fintype.sum_bool]
  split
  · rename_i ht'
    have no : ¬ ∃ k ∈ range (destination C (j,false)).card, cellOf hn C (W) j false k = (A) :=
      fun hit => onChain_unique hn C (W) j (A) ⟨ht',hit⟩
    rw [if_neg no,add_zero]
  rw [zero_add]
  split
  · exact le_rfl
  exact flowLimit_nn (T:=T) C L hc ht P j

theorem adjusted_flow_region :
    Qa (A) - Y (A) ≤ ∑ V ∈ (L.localPlan P).final, shift P V := by
  have bound : Q (A) - Y (A) ≤ ∑ j, limit j := by
    unfold augmented localMass
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases clear : Cleared C (rt) j
    · simp only [if_pos clear,sub_zero]
      exact flowLimit_nn (T:=T) C L hc ht P j
    rw [if_neg clear,if_neg clear,← sum_sub_distrib]
    exact augmented_link (T:=T) hn C L hc ht P j clear
  refine (sub_le_sub (adjusted_le (T:=T) hn C L hc ht en (A)) le_rfl).trans (bound.trans ?_)
  unfold flowLimit shift
  rw [sum_comm]
  refine sum_le_sum fun V hv => ?_
  have h := sum_linkOut_le C (edges) hc ht (T:=T) P.P V
  have child := (L.localPlan P).final_sub hv
  rw [HeadTripod.outMass_outer P (P.mem_children.mp child).2] at h
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right h (chance_nn (hx:=hx) P V child)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.adjusted_flow_region
