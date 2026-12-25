import Reservations.CloudAcyclicRestore
import Reservations.CloudAcyclicLayer
import Reservations.PathAdvanceSeriesTest

/-! # Full terminal components in the most constrained layers -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card}

/-- At zero heavy cycle rank with no spare terminals, each counted
terminal retains at least two of its three neighbors in the terminal graph. -/
theorem BranchForest.counted_degree (b : q.BranchForest H T J)
    (zero : q.cycles J = 0) (empty : q.spare H J = 0) (w : ℝ)
    (u : Piece n) (hu : u ∈ q.terminals J \ q.uncounted J w) :
    2 ≤ ((q.terminals J).filter ((core R.graph J).Adj u)).card := by
  obtain ⟨ut,un⟩ := mem_sdiff.mp hu
  have hit : u ∈ q.counted J w := by
    by_contra hn
    exact un (mem_sdiff.mpr ⟨ut,hn⟩)
  have three := (mem_filter.mp (mem_filter.mp hit).1).2.2.2.1
  have basis : H = q.heavyPool J := by
    have h := q.cycles_eq b.rel b.base
    rw [zero,zero_add] at h
    exact eq_of_subset_of_card_le b.base.sub h.ge
  have exc := b.excess_valence zero
  have one : q.valence H u ≤ 1 := by
    have le := single_le_sum (s:=q.terminals J) (f:=fun v => q.valence H v - 1)
      (fun _ _ => Nat.zero_le _) ut
    omega
  have low : usable R.graph J u ⊆ (q.terminals J).filter ((core R.graph J).Adj u) ∪
      J.filter ((q.indexed H).Adj u) := by
    intro z hz
    obtain ⟨zj,e⟩ := mem_usable.mp hz
    by_cases zo : z ∈ q.ordinary
    · exact mem_union_right _ (mem_filter.mpr ⟨zj,by
        rw [basis]
        exact (q.ordinary_link b.rel.1 zj zo (usable_symm (q.terminal_sub J ut) hz)).symm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨zj,zo⟩,e⟩)
  have ub := (card_le_card low).trans (card_union_le _ _)
  rw [three,←q.neighbor_valence (b.base.sub.trans inter_subset_right)] at ub
  omega

namespace PriceRun
variable {B : q.BlockTrees} {Seed : q.PriceSeed} (P : PriceRun Seed B)

/-- The discount bound is sharpened only at a layer that violates the
old price. Those layers already have zero spare, zero surplus and at
least three uncounted vertices. -/
theorem strong_discount (hx : x ∈ subtourLP n) (hq : q.Full) (hs : Seed.Ordinary)
    (b : q.BranchForest (B.heavy J) T J) (zero : q.cycles J = 0)
    (many : 3 ≤ (q.isolates J \ q.marked J).card)
    (hk : 2 ≤ (q.heavyClasses (B.heavy J) J).card)
    (S : Labels q.final.card) (g : q.Assignments J S)
    (o : q.Orientation (B.heavy J) J) (w : ℝ) (bad : o.risk S (P.discounted J).card w) :
    3*((P.discounted J).card:ℤ) + 4 ≤ 2*((q.heavyClasses (B.heavy J) J).card:ℤ) +
      (q.countedIsolates J w).card + (q.uncountedHeavy J w).card := by
  obtain ⟨ae,_,tight,_,_,_⟩ := P.risk_restriction hx hq hs b zero (by omega) hk o g bad
  have hu : 3 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have layer := o.exit_layer g b.rel.1 b.base (w:=w)
    (fun _ h => o.tight_image g b.rel.1 b.base (by omega) tight h)
    b.rel.2.1 hu (b.counted_degree zero ae w)
  have size := layer.terminal_total (sdiff_subset.trans sdiff_subset)
  have disc := P.full_discount_count hs b.rel b.first
  have diff := card_sdiff_add_card_eq_card
    (show q.uncounted J w ⊆ q.terminals J from sdiff_subset)
  have um := q.uncounted_total b.rel.1 b.base w
  unfold spare at ae
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.strong_discount
