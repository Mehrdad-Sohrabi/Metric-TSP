import Reservations.PathSparseStrategy
import Reservations.PathPackingGap
import Reservations.PathBridgeFunding
import Reservations.PathTriadBridge

/-!
# Section 6, pressure funding on top of the optimized sparse strategy

Subtract the actual pressure and bridge allowances once, retaining
negative balances even on blocks that have no positive charge.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def localGap (J : Finset (Piece n)) :=
  (if q.active J ∧ q.complex J then P.blockNet A G J else 0) -
    P.xp A G J - (q.pressureCredit J + q.bridgeCreditAt J)

def openPrice (J : Finset (Piece n)) :=
  P.pendingLocal J ∧ (q.Triad J → P.bridgeException J)

theorem open_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.openPrice J := by
  have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  have hb := q.bridgeCreditAt_nn hx hj
  rw [localGap] at h
  split at h
  next ha =>
    have he : q.relevant J := ⟨hj,ha⟩
    have ht : (q.terminals J).card ≠ 2 := by
      intro ht
      have hh := P.two_terminal A G hx hq hS hf hsat hp he ht
      unfold remainingPrice at hh
      linarith only [h,hh,hb]
    refine ⟨⟨ha.1,by have := q.relevant_two he; omega,?_⟩,?_⟩
    · intro hc
      linarith only [h,hb,hn,P.contact_paid A G hx hq hS hsat he hc]
    intro g
    by_contra hc
    have hh := P.triad_bridge A G hx hq hS hsat hf g hc
    unfold remainingPrice at hh
    linarith only [h,hh]
  linarith only [hn,hb,q.pressureCredit_nn J,h]

theorem actual_local (hx : x ∈ subtourLP n) (hq : q.Full) (hf : A.funded S.book) :
    (∑ J ∈ q.cyclic.filter (fun J => q.active J ∧ q.complex J), P.blockNet A G J) ≤
      (∑ J ∈ q.cyclic, P.localGap A G J) +
      (∑ J ∈ q.cyclic, (q.pressureCredit J + q.bridgeCreditAt J)) +
      (∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J)/(Column.v:ℝ) := by
  have h₁ : (∑ J ∈ q.cyclic, P.xp A G J) ≤
      (∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J) / (Column.v:ℝ) := by
    rw [sum_div]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hj _ => P.xp_nn A G hx hq hf hj)
  refine le_trans ?_ (add_le_add le_rfl h₁)
  rw [sum_filter,← sum_add_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun J _ => by rw [localGap]; ring)

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} (a : Played P W)

def afterBridges := ∑ R, R.price*∑ J ∈ (L.localPlan R).cyclic,
  (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J

def comparison : Prop := a.afterPacking + (Column.v:ℝ)*a.afterBridges ≤
    P.chordSaving + α*P.middleTotal + (Column.v:ℝ)*L.smallSupport

theorem afterBridges_bound (hc : IsMetric c) (r : Fin n) (full : ∀ R, (L.localPlan R).Full) :
    a.afterLocal + L.smallSupport ≤
      a.afterBridges + (L.childE + wi*(L.HO + 2*rootCharge hc d r) + L.articulationDraw) +
      a.premiums/(Column.v:ℝ) := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).actual_local (a.dirs R) (a.pairs.earlier R) hx (full R) (a.funded R))
    (show 0 ≤ R.price from (d.positive R.level).le)
  have hh := L.pressure_and_bridges hc r
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at h hh
  unfold afterLocal afterBridges premiums PriceFamily.XP
  linarith only [h,hh]

namespace Tracking
variable {a} (t : a.Tracking)

theorem priced_of_comparison (hc : IsMetric c) (r : Fin n)
    (full : ∀ R, (L.localPlan R).Full) (h : t.Optimized) (hs : a.comparison) : t.priced hc r := by
  have hp := mul_le_mul_of_nonneg_left (a.afterBridges_bound hc r full) v_pos.le
  rw [mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at hp
  unfold comparison at hs
  unfold priced freeLocal
  linarith only [hp,hs,t.afterPacking_bound h]

theorem comparison_of_blockwise (full : ∀ R, (L.localPlan R).Full)
    (h : t.Optimized)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).sparseGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic → (P.search R).openPrice J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.comparison := by
  have hg : a.afterPacking ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (gain R J hj ((P.search R).uncovered_of_pos (a.dirs R)
      (a.pairs.earlier R) hx (full R) (h.shares R) hj hp))
  have hp : a.afterBridges ≤ 0 := by
    refine sum_nonpos fun R _ => mul_nonpos_of_nonneg_of_nonpos (d.positive R.level).le
      (sum_nonpos fun J hj => le_of_not_gt fun hp => ?_)
    exact hp.not_ge (price R J hj ((P.search R).open_of_pos (a.dirs R) (a.pairs.earlier R)
      hx (full R) (ordinary L R) (a.funded R) (h.saturated R) (h.parallel R) hj hp))
  have hα : 0 ≤ α := (Rat.cast_nonneg (K := ℝ)).mpr Paths.Price.triangle.1
  exact le_trans (add_nonpos hg (mul_nonpos_of_nonneg_of_nonpos v_pos.le hp))
    (add_nonneg (add_nonneg P.chord_nn (mul_nonneg hα P.middle_nn))
      (mul_nonneg v_pos.le L.smallSupport_nn))

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_of_comparison
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.comparison_of_blockwise
