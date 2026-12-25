import Reservations.PathAdvanceBidPrice
import Reservations.PathAdvanceLeaf
import Reservations.PathNextAmount

/-!
# §6.7. Only a leaf with a cheap displacement can be outstanding

The full premium difference of both alternative links pays a leaf
whose displacement costs too much. The selected leaves are disjoint,
and the difference was withheld from the tour payments before forming
the bids. This argument includes arbitrary numbers of missed tests,
earlier edges, and untracked links.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Paths.Price (Λ)
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U W : Piece n}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

def Movable (J) (W) :=
  ∃ U V, q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W ∧ q.SecondChord J U W V ∧
    P.linkRate V W - P.linkRate U W < (Column.v:ℝ)*Λ

def movableLeaves (J) := (q.isolates J).filter (P.Movable J)

theorem immovable_paid (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J)
    (p : q.PendingLeaf (B.heavy J) (q.portion P.tree J) J U W)
    (no : ¬ P.Movable J W) :
    (Column.v:ℝ)*0.019071 ≤ P.alternativeSum J W := by
  obtain ⟨V,Y,ne,hv,hy,_,mass⟩ := p.alternatives
  have old : W ∈ q.neighbors U := mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp b.g.rel.1).1 (mem_sdiff.mp (mem_filter.mp p.terminal).1).1,
      q.indexed_le (b.tree.sub.trans (q.block_sub J)) p.attached⟩
  exact P.expensive_pair hx hs b p.ordinary p.terminal old hv.1 hy.1 ne
    hv.2.2.1 hy.2.2.1 mass (le_of_not_gt fun c => no ⟨U,V,p,hv,c⟩)
    (le_of_not_gt fun c => no ⟨U,Y,p,hy,c⟩)

variable (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem immovable_total (hx : x ∈ subtourLP n) (hs : S.Ordinary) :
    ((M.claims \ P.movableLeaves J).card:ℝ) * ((Column.v:ℝ)*0.019071) ≤ P.rebateAt J := by
  have sub : M.claims \ P.movableLeaves J ⊆ q.isolates J :=
    sdiff_subset.trans (filter_subset _ _)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (P.alternativeSum_le hx sub)
  intro W hw
  obtain ⟨U,_,_,p⟩ := M.claim_at hx (mem_sdiff.mp hw).1
  exact P.immovable_paid hx hs M.path p
    (fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨sub hw,h⟩))

theorem movable_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    (Column.v:ℝ)*P.localGap A G J ≤ P.rebateAt J +
      ((M.claims ∩ P.movableLeaves J).card:ℝ) * ((Column.v:ℝ)*0.019071) := by
  have h : P.localGap A G J ≤ (M.claims.card:ℝ)*0.019071 := by
    linarith only [P.amount_le A G M hx hq hs hsat hm,
      mul_nonneg qe_nonneg (q.hard_nn hx J),mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)]
  have card := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter M.claims (P.movableLeaves J))
  rw [Nat.cast_add] at card
  refine le_trans (mul_le_mul_of_nonneg_left h v_pos.le)
    (le_trans ?_ (add_le_add (P.immovable_total M hx hs) le_rfl))
  rw [← card]
  exact le_of_eq (by ring)

include M in
theorem shortfall_movable (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) (positive : 0 < P.shortfall A G J) :
    ∃ W ∈ M.claims, P.Movable J W := by
  obtain ⟨hj,_,hr⟩ := P.shortfall_rebate A G hx positive
  have h := P.movable_bound A G M hx hq hs hsat hm
  by_contra! no
  have empty : M.claims ∩ P.movableLeaves J = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro W hw
    exact no W (mem_inter.mp hw).1 (mem_filter.mp (mem_inter.mp hw).2).2
  rw [empty,card_empty,Nat.cast_zero,zero_mul,add_zero] at h
  linarith only [h,hr,P.softMargin_nn A G J,mul_nonneg v_pos.le
    (q.cutDeficit_nn (mem_filter.mp hj).1)]

include M in
theorem shortfall_move_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) :
    P.shortfall A G J ≤ R.price *
      (((M.claims ∩ P.movableLeaves J).card:ℝ) * ((Column.v:ℝ)*0.019071)) := by
  obtain ⟨hj,act,_⟩ := M.path.g.rel
  refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
  rw [requested,ite_eq_left (And.intro hj act),mul_assoc,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  linarith only [P.movable_bound A G M hx hq hs hsat hm,P.softMargin_nn A G J,
    mul_nonneg v_pos.le (q.cutDeficit_nn (mem_filter.mp hj).1)]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shortfall_movable
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shortfall_move_price
