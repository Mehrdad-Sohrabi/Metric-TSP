import Reservations.PathAdvanceRoutePendant
import Reservations.PathAdvanceWeakBalance

/-!
# Restricting fan charges to claimed low cuts

An unclaimed split still leaves its entire claimant allowance unused.
Spend a portion of that allowance to erase all fans outside the
pendant sets. Each remaining fan has at least thirteen ordinary
neighbors outside the claimants in an unmarked block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def chargedCuts := (q.splitIsolates J).filter fun W =>
  ∃ U ∈ M.claimants, W ∈ q.pendantSet H T J U ∧ W ∈ q.neighbors U

def chargedFans := M.chargedCuts ∩ q.fanCuts J

theorem charged_count : (q.fanCuts J).card + M.claimants.card ≤
    M.chargedFans.card + (q.splitIsolates J).card := by
  have one (U) (hu : U ∈ M.claimants) : ∃ W ∈ q.pendantSet H T J U, W ∈ M.chargedCuts := by
    obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
    obtain ⟨W,hw,uw⟩ := (M.assigned he).chord ok
    exact ⟨W,hw,mem_filter.mpr ⟨isolate_contact_cut M.path.rel.1 (M.assigned he).owner (q.pendantSet_sub hw)
      (q.neighbors_mem uw).2,U,hu,hw,uw⟩⟩
  choose! pick hp hsp using one
  have claim : M.claimants.card ≤ M.chargedCuts.card := by
    refine card_le_card_of_injOn pick hsp ?_
    intro U hu V hv eq
    by_contra ne
    exact disjoint_left.mp (q.pendantSet_disjoint ne) (hp U hu) (eq ▸ hp V hv)
  have sub : M.chargedCuts ∪ q.fanCuts J ⊆ q.splitIsolates J :=
    union_subset (filter_subset _ _) (inter_subset_right.trans (filter_subset _ _))
  have count := card_union_add_card_inter M.chargedCuts (q.fanCuts J)
  have := card_le_card sub
  unfold chargedFans
  omega

theorem charged_degree (hm : (q.marked J).card = 0) (hw : W ∈ M.chargedFans) :
    13 ≤ (((J ∩ q.ordinary) \ M.claimants).filter (R.graph.Adj W)).card := by
  obtain ⟨hc,hf⟩ := mem_inter.mp hw
  obtain ⟨_,U,_,own,_⟩ := mem_filter.mp hc
  have small := M.three_at_low_cut (mem_inter.mp hf).2 own
  have large := (fan_degree hm hf).1
  have sub : ((J ∩ q.ordinary).filter (R.graph.Adj W)) ⊆
      (((J ∩ q.ordinary) \ M.claimants).filter (R.graph.Adj W)) ∪
        (M.claimants.filter fun V => W ∈ q.neighbors V) := by
    intro V hv
    obtain ⟨vo,wv⟩ := mem_filter.mp hv
    by_cases h : V ∈ M.claimants
    · have wi := q.pendantSet_sub own
      have wj := (mem_sdiff.mp (mem_filter.mp wi).1).1
      exact mem_union_right _ (mem_filter.mpr ⟨h,mem_filter.mpr
        ⟨q.blocks.sub _ (mem_filter.mp M.path.rel.1).1 wj,wv.symm⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨vo,h⟩,wv⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

variable (N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

theorem route_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) :
    P.localGap A G J + 0.595*(q.spare (B.heavy J) J:ℝ) +
      0.074*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.200*(((q.isolates J ∩ q.marked J).card):ℝ) ≤
        0.049*(N.chargedFans.card:ℝ) + 0.365*(((q.marked J \ q.isolates J).card):ℝ) +
        0.418*(q.cycles J:ℝ) + q.cutDeficit J := by
  have card : (N.claimants.card:ℝ) ≤ ((q.splitIsolates J).card:ℝ) :=
    by exact_mod_cast N.claim_split
  have sub : ((q.splitIsolates J).card:ℝ) ≤ ((q.isolates J).card:ℝ) :=
    by exact_mod_cast (card_le_card (show q.splitIsolates J ⊆ q.isolates J from filter_subset _ _))
  have cnt : ((q.busySplits J).card:ℝ) + 3*((q.splitIsolates J).card:ℝ) + 6 ≤
      ((q.fanCuts J).card:ℝ) + 3*((q.terminals J).card:ℝ) := by exact_mod_cast fan_count hj
  have adj : ((q.fanCuts J).card:ℝ) + (N.claimants.card:ℝ) ≤
      (N.chargedFans.card:ℝ) + ((q.splitIsolates J).card:ℝ) := by exact_mod_cast N.charged_count
  have first := P.branch_net A G N hx hq hs hsat
  have count := N.initial_exception_rates
  unfold spare at first count ⊢
  push_cast at first count ⊢
  linarith only [first,N.weak_rates hx hq,count,card,sub,cnt,adj,quiet_debit hx hj,
    mul_nonneg qe_nonneg (q.hard_nn hx J),q.bridgeCreditAt_nn hx hj.1,
    mul_nonneg tariff_values.2.1 (N.free_nn hx)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.route_limit
