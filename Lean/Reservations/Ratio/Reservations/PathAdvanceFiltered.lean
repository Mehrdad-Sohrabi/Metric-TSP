import Reservations.PathAdvanceCounts
import Reservations.PathAdvanceFew
import Reservations.PathAdvanceMovable

/-!
# Which pendant blocks can still contribute to the aggregate inequality?

A nonzero charge in a small block needs a genuine non-tree conflict
between two eligible ordinary vertices. The existing three counting
limits are intersected with the set of leaves whose moves are cheap.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def chordConflict (J) :=
  ∃ U ∈ J ∩ q.ordinary, ∃ V ∈ J ∩ q.ordinary,
    0 < q.eligibleAt (q.portion P.tree J) J G U ∧ 0 < q.eligibleAt (q.portion P.tree J) J G V ∧
    R.graph.Adj U V ∧ ¬(q.indexed P.tree).Adj U V

theorem conflict_of_difficult (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hard : ¬P.simpleEligible A G J) :
    P.chordConflict G J ∧ 0.05*P.reduced A G J < q.chordWeight (q.portion P.tree J) J G := by
  refine ⟨?_,lt_of_not_ge fun h => hard (.inr h)⟩
  by_contra none
  have member {U} (hU : 0 < q.eligibleAt (q.portion P.tree J) J G U) : U ∈ q.ordinary := by
    rw [eligibleAt] at hU
    split at hU
    · exact (q.prize_le hx hq hj hU).1
    exact (lt_irrefl _ hU).elim
  let col := (q.indexed_forest P.search.forest).coloringTwo
  apply hard
  refine .inl ⟨fun U => col U = 0,?_⟩
  intro U hu hU V hv hV edge same
  have he : (q.indexed P.tree).Adj U V :=
    by_contra fun h => none ⟨U,mem_inter.mpr ⟨hu,member hU⟩,
      V,mem_inter.mpr ⟨hv,member hV⟩,hU,hV,edge,h⟩
  apply col.valid he
  change col U = 0 ↔ col V = 0 at same
  omega

def disputed (J : Finset (Piece n)) :=
  (0.047 < P.lightScore A G J ∨ 39 ≤ P.failures J ∧ 26 ≤ (q.isolates J).card) ∧
  (15 ≤ P.failures J ∧ 10 ≤ (q.isolates J).card ∨
    P.chordConflict G J ∧ 0.05*P.reduced A G J < q.chordWeight (q.portion P.tree J) J G)

def disputedLeaves (J : Finset (Piece n)) :=
  if P.disputed A G J then min (P.leafUnits A G J) (P.movableLeaves J).card else 0

def remainingUnits (J : Finset (Piece n)) :=
  0.300*(P.outsideUnits A G J:ℝ) + 0.019071*(P.disputedLeaves A G J:ℝ)

theorem dispute_of_shortfall (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (ha : A.AllShares)
    (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)
    (hm : (q.marked J).card = 0) (pos : 0 < P.shortfall A G J) :
    P.disputed A G J := by
  have lim : 3*M.claims.card ≤ P.failures J := (M.claim_limits hx).1
  have hi := (M.claim_limits hx).2
  constructor
  · by_cases few : M.claims.card ≤ 12
    · exact .inl (lt_of_not_ge fun low => pos.not_ge
        (P.shortfall_light A G M hx hq hs hsat hm (.inl ⟨low,few⟩)))
    exact .inr ⟨by omega,by omega⟩
  by_cases few : M.claims.card ≤ 4
  · exact .inr (P.conflict_of_difficult A G hx hq M.path.g.rel.1 fun cheap => pos.not_ge
      (P.shortfall_four A G M hx hq hs hsat ha hm cheap few))
  exact .inl ⟨by omega,by omega⟩

theorem filtered_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) (ha : A.AllShares)
    (J : Finset (Piece n)) :
    P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.remainingUnits A G J := by
  have ho : 0 ≤ 0.300*(P.outsideUnits A G J:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hd : 0 ≤ 0.019071*(P.disputedLeaves A G J:ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  have pr := mul_nonneg (show 0 ≤ R.price from (d.positive _).le) v_pos.le
  rcases le_or_gt (P.shortfall A G J) 0 with small|pos
  · exact small.trans (mul_nonneg pr (add_nonneg ho hd))
  obtain ⟨hj,active,price,_⟩ := P.shortfall_support A G hx pos
  have h : 0 < P.localGap A G J := (q.cutDeficit_nn (mem_filter.mp hj).1).trans_lt price
  have init : P.shortfall A G J ≤ R.price*(Column.v:ℝ)*P.localGap A G J := by
    refine (sub_le_self _ (P.extraBid_nn A G J _)).trans ?_
    rw [requested,ite_eq_left (And.intro hj active)]
    exact (sub_le_self _ (mul_nonneg (d.positive R.level).le
      (add_nonneg (P.rebateAt_nn hx J) (P.softMargin_nn A G J)))).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (q.cutDeficit_nn (mem_filter.mp hj).1)) pr)
  by_cases outside : P.outsideSupport A G J
  · refine init.trans (mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right hd)) pr)
    have lim := P.outside_cap A G hx hq hs hf hsat hp hj
    rwa [outsideGap,ite_eq_left outside] at lim
  have hb := P.bounded_of_pos A G hx hq hs hf hsat hp hj h
  have h₅ := P.five_of_positive A G hx hq hs hf hsat hp hj h
  have test := P.failures_of_positive A G hx hq hs hf hsat hp hj h
  have hm : (q.marked J).card = 0 := Nat.eq_zero_of_not_pos fun hm =>
    outside ⟨hb,h₅,test,.inl hm⟩
  have ht : (q.terminals J).card = (q.isolates J).card+2 := by
    by_contra ne
    have small : P.failures J ≤ 7 := by
      by_contra! large
      exact outside ⟨hb,h₅,test,.inr ⟨ne,large⟩⟩
    exact ne (hb.1.short hm small).1.g.size
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have g : q.TwoPoles J := ⟨hr,ht,by have := r.multiple; omega⟩
  have mem := (mem_filter.mp hj).1
  have b : q.Straight (B.heavy J) (q.portion P.tree J) J :=
    ⟨g,by rw [g.rank,r.prior.shape.poles g],B.basis J mem,
      q.portion_forest A.tree mem,B.fixed_on A.extendsFixed mem⟩
  obtain ⟨M⟩ := b.has_batch
  have disputed' := P.dispute_of_shortfall A G hx hq hs hsat ha M hm pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ho) pr)
  rw [disputedLeaves,ite_eq_left disputed']
  rcases min_choice (P.leafUnits A G J) (P.movableLeaves J).card with e|e
  · rw [e]
    exact init.trans (mul_le_mul_of_nonneg_left (P.pending_bound A G hx hq hs hf hsat hp hj h hm ht) pr)
  rw [e]
  have move := P.shortfall_move_price A G M hx hq hs hsat hm
  have sub : ((M.claims ∩ P.movableLeaves J).card:ℝ) ≤ (P.movableLeaves J).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  linarith only [move,mul_le_mul_of_nonneg_left sub pr]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.filtered_limit
