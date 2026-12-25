import Reservations.WallChainNodes
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The revised entering volume is bounded by the same cut
and the same incoming pools at removed cells. -/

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


theorem entry_cap (live : ¬ Cleared C (rt) r.1) (i : ℕ) :
    lostStep i + carry i ≤ Hd r.1 (node i).val (node i).val * F (E (node i).val) := by
  have opp := (sideOf_disjoint (adjOf C r.1) r.2).mono_left (cellOf_sub hn C (W) r.1 r.2 i)
  have cap : (share) i ≤ Hd r.1 (node i).val (node i).val :=
    massIn_le_out _ (clearedPor_le C (edges) hc ht (rt) r.1)
      (fun e => ((C.fullPrescription T).links (edges) hc ht).nn _ e) (rt) r.2 _ opp
  exact (total_cap (T:=T) hn C L hc ht r i).trans
    (mul_le_mul cap (reach_le (hx:=hx) hn C (W) (rt) r.1 r.2 live (le_refl i))
      (frequency_nn _) (linkOut_nonneg C (edges) hc ht r.1 _ _))

theorem onward_cap (live : ¬ Cleared C (rt) r.1) (i : ℕ) :
    carry i ≤ Hd r.1 (node i).val (node (i+1)).val *
      F (min (E (node i).val) (E (node (i+1)).val)) := by
  have opp := (sideOf_disjoint (adjOf C r.1) r.2).mono_left (cellOf_sub hn C (W) r.1 r.2 i)
  have cap : (share) (i+1) ≤ Hd r.1 (node i).val (node (i+1)).val :=
    massIn_le_out _ (clearedPor_le C (edges) hc ht (rt) r.1)
      (fun e => ((C.fullPrescription T).links (edges) hc ht).nn _ e) (rt) r.2 _ opp
  refine mul_le_mul cap ?_ (frequency_nn _) (linkOut_nonneg C (edges) hc ht r.1 _ _)
  rcases le_total (E (node i).val) (E (node (i+1)).val) with small|large
  · rw [min_eq_left small]
    exact reach_le (hx:=hx) hn C (W) (rt) r.1 r.2 live (Nat.le_succ i)
  rw [min_eq_right large]
  exact reach_le (hx:=hx) hn C (W) (rt) r.1 r.2 live (le_refl (i+1))

variable (A : (ofBands d hn).Node)
theorem augmented_row_cap (live : ¬ Cleared C (rt) r.1) (ha : ((sched).children A).Nonempty) :
    arrive A ≤ if ∃ i ∈ range size, node i = A then Hd r.1 A.val A.val * F (E A.val)
      else 0 := by
  unfold augmentedRow
  split
  · rename_i hex
    obtain ⟨i,hi,he⟩ := hex
    rw [sum_eq_single_of_mem i hi,if_pos he]
    · have h := entry_cap (T:=T) hn C L hc ht r live i
      rwa [he] at h
    intro k _ hk
    refine ite_eq_right (fun hit => hk ?_)
    have hch : ((sched).children (node i)).Nonempty := by rw [he]; exact ha
    exact Family.freeSeq_inj hch (hit.trans he.symm)
  rename_i off
  exact le_of_eq (sum_eq_zero fun i hi => ite_eq_right (fun hit => off ⟨i,hi,hit⟩))

theorem cut_cap (away : (rt) ∉ A.val) :
    Q A ≤ (2 + E A.val) * F (E A.val) := by
  have ne := (sched).ne _ A.property
  have he := excess_nonneg x hx A.val ne
  have hf := HeadPole.F_nn he
  obtain ⟨v,hv⟩ := ne
  by_cases hs : A.val = {v}
  · rw [augmented_zero (T:=T) hn C L hc ht A (.inr ⟨v,hs⟩)]
    exact mul_nonneg (add_nonneg zero_le_two he) hf
  obtain ⟨B,hB,_⟩ := (sched).point_child hv hs
  have h := sum_linkOut_le C (edges) hc ht (T:=T) A.val A.val
  rw [outMass_self] at h
  have eq : 2 + E A.val = cutSum x A.val := by
    rw [Grid.excess,if_neg (show A.val ≠ univ from fun e => away (e ▸ mem_univ _))]
    ring
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hf)
  rw [sum_mul]
  unfold augmented
  refine sum_le_sum fun j _ => ?_
  have nn := mul_nonneg (linkOut_nonneg C (edges) hc ht (T:=T) j A.val A.val) hf
  split
  · exact nn
  rename_i live
  refine (sum_le_sum fun b _ => augmented_row_cap (T:=T) hn C L hc ht (j,b) A live ⟨B,hB⟩).trans ?_
  rw [Fintype.sum_bool]
  split
  · rename_i ht'
    have no : ¬ ∃ k ∈ range (destination C (j,false)).card, cellOf hn C (W) j false k = A :=
      fun hit => onChain_unique hn C (W) j A ⟨ht',hit⟩
    rw [if_neg no,add_zero]
  rw [zero_add]
  split
  · exact le_rfl
  exact nn

theorem removed_cap (rm : A.val ∈ L.removals) :
    Q A ≤ inbound C A.val * F (E A.val) := by
  have hf := HeadPole.F_nn (excess_nonneg x hx A.val ((sched).ne _ A.property))
  obtain ⟨v,hv⟩ := (sched).ne _ A.property
  by_cases hs : A.val = {v}
  · rw [augmented_zero (T:=T) hn C L hc ht A (.inr ⟨v,hs⟩)]
    exact mul_nonneg (inbound_nn C hx A.val) hf
  obtain ⟨B,hB,_⟩ := (sched).point_child hv hs
  unfold augmented inbound atChild
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (edge_nn _ hx _ _) hf
  rename_i live
  rw [edge_credit_eq,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact (augmented_row_cap (T:=T) hn C L hc ht (j,b) A live ⟨B,hB⟩).trans
    (start_bound hn C L hc ht (T:=T) (W) prefers rm j b)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.cut_cap
#print axioms Reservations.Laminar.ChainWalls.removed_cap
