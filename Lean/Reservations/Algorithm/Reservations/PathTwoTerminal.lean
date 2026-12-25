import Reservations.PathDoublePremium
import Reservations.PathParallelUnmarked

/-!
# Completion of the two-terminal comparison of Section 6.7

These local inequalities apply to the same assigned directions as
the path-tour proof, independently of the current fixed-edge parity.
They cover every active complex two-terminal block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B) (A : RegionalDirections B P.tree)
  (G : Edges n)

theorem xp_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hf : A.funded S.book)
    (hj : J ∈ q.blocks.blocks) : 0 ≤ P.xp A G J :=
  div_nonneg (A.premiumGap_nonneg G S.book P.labels hx hq hf hj) v_pos.le

theorem double_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2) (hs : (q.strings J).card = 2) :
    P.remainingPrice A G J ≤ 0 := by
  have hb := (mem_filter.mp hj.1).1
  obtain ⟨s⟩ := (A.blocks J hj.1).single_exists hj ht hs (P.order.priority hx hq J hb)
    (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb) (hsat J hj.1) (hp J hj ht)
  exact P.double_reduction A G hx hq hS hp hj ht hs (q.parallel_pair_unmarked hj ht hs)
    (A.single_refund G s hx hq) (A.single_premium G S.book P.labels s hx hq hf)

theorem two_terminal (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2) :
    P.remainingPrice A G J ≤ 0 := by
  have h := hj.2.2
  unfold complex at h
  rcases (by omega : (q.strings J).card = 2 ∨ 3 ≤ (q.strings J).card) with hs|hs
  · exact P.double_paid A G hx hq hS hf hsat hp hj ht hs
  exact sub_nonpos.mpr ((sub_le_self _ (P.xp_nn A G hx hq hf (mem_filter.mp hj.1).1)).trans
    (P.parallel_paid A G hx hq hS hsat hp hj ht hs))

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.two_terminal
