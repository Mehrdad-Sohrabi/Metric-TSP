import Reservations.PathAdvanceUnspent
import Reservations.PathAdvanceBidPrice
import Reservations.PathAdvanceLeaf

/-!
# Selecting an unpaid leaf after all rebates

Take a largest remaining charge. Its multiple by the number of claims
covers every residual leaf charge in the block. Its bid also has to
pay for the original tests and edits, estimated here from their
actual reduced score.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
open Paths.Polygon.Problem (ζ)
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

def netAt (W : Piece n) := (Column.v:ℝ)*M.leftAt W - P.alternativeSum J W

theorem netAt_le (hx : x ∈ subtourLP n) (W) : P.netAt M W ≤ (Column.v:ℝ)*M.leftAt W :=
  sub_le_self _ (sum_nonneg fun _ he =>
    P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp (mem_filter.mp he).1).1).1)

def lightScore (J) :=
  P.reduced A G J - (P.prior A G J + P.offset J + (Column.v:ℝ)*q.cutDeficit J)/ζ

theorem lightScore_eq (J) :
    ζ*P.lightScore A G J = ζ*P.reduced A G J -
      (P.prior A G J + P.offset J + (Column.v:ℝ)*q.cutDeficit J) := by
  rw [lightScore,mul_sub,mul_div_cancel₀]
  norm_num [ζ,Column.zeta,Column.mu,Column.rho]

theorem lightScore_le (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    P.lightScore A G J ≤ P.reduced A G J := by
  have prior' : 0 ≤ P.prior A G J := by
    rw [prior,RegionalDirections.priorAt,dite_eq_left hj]
    exact (A.blocks J hj).pre_nonnegative G S.book P.labels
  exact sub_le_self _ (div_nonneg (add_nonneg (add_nonneg prior' (P.offset_nn hx J))
    (mul_nonneg v_pos.le (q.cutDeficit_nn (mem_filter.mp hj).1)))
    (by norm_num [ζ,Column.zeta,Column.mu,Column.rho]))

theorem peak_charge (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) (positive : 0 < P.shortfall A G J) :
    ∃ W ∈ M.claims, 0 < P.netAt M W ∧
      R.price*P.bestOffer A G J + P.request A G J ≤
      R.price*(ζ*P.lightScore A G J + (Column.B:ℝ)*(J ∩ A.edits G).card +
        (M.claims.card:ℝ)*P.netAt M W) := by
  have ht : (Column.v:ℝ)*P.localGap A G J - P.rebateAt J ≤ ∑ W ∈ M.claims, P.netAt M W := by
    rw [show (∑ W ∈ M.claims, P.netAt M W) =
        (Column.v:ℝ)*(∑ W ∈ M.claims, M.leftAt W) -
        (∑ W ∈ M.claims, P.alternativeSum J W) by rw [mul_sum,← sum_sub_distrib];rfl]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (P.exact_leaves A G M hx hq hs hsat hm) v_pos.le)
      (P.alternativeSum_le hx (filter_subset _ _))
  obtain ⟨hj,active,hr⟩ := P.shortfall_rebate A G hx positive
  have h₀ := mul_nonneg v_pos.le (q.cutDeficit_nn (mem_filter.mp hj).1)
  have hp : 0 < ∑ W ∈ M.claims, P.netAt M W := by
    linarith only [ht,h₀,hr,P.softMargin_nn A G J]
  have nonempty : M.claims.Nonempty := by
    by_contra! empty
    rw [empty,sum_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨W,hw,max⟩ := exists_max_image M.claims (P.netAt M) nonempty
  have hmax := sum_le_sum max
  rw [sum_const,nsmul_eq_mul] at hmax
  refine ⟨W,hw,pos_of_mul_pos_right (hp.trans_le hmax) (Nat.cast_nonneg _),?_⟩
  have hp' : 0 < P.requested A G J := positive.trans_le (sub_le_self _ (P.extraBid_nn A G J _))
  rw [request,max_eq_right hp'.le,requested,ite_eq_left (And.intro hj active),mul_assoc,
    ← mul_sub,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  rw [P.lightScore_eq A G]
  have fee : P.offset J - P.softGap A G J ≤ P.softMargin A G J := le_max_right _ _
  rw [softGap,sparseGap,pendingGap] at fee
  linarith only [ht,hmax,fee]

theorem edits_cost (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    0.068*(J ∩ A.edits G).card ≤ P.softMargin A G J +
      (Column.v:ℝ)*q.cutDeficit J + (ζ-1/3)*P.lightScore A G J := by
  have cut := P.lightScore_eq A G J
  have low := P.lightScore_le A G hx hj
  have fee : P.offset J - P.softGap A G J ≤ P.softMargin A G J := le_max_right _ _
  rw [softGap,sparseGap,pendingGap] at fee
  have hOffer := (P.offer_le A G (J:=J) (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  rw [offer] at hOffer
  have rate : (0.068:ℝ) ≤ 1-(Column.theta:ℝ)-Column.rho-3*(Column.B:ℝ)-reserveCost/3 := by
    norm_num [reserveCost,Column.theta,Column.rho,Column.B,Column.f,Column.fH,Column.zeta,Column.mu]
  linarith only [cut,low,fee,(max_le_iff.mp hOffer).2,
    mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg (J ∩ A.edits G).card)]

theorem counts_no_edits (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0) (positive : 0 < P.shortfall A G J)
    (low : (P.lightScore A G J ≤ 1 ∧ M.claims.card ≤ 7) ∨
      (P.lightScore A G J ≤ 0.047 ∧ M.claims.card ≤ 12)) :
    ¬(J ∩ A.edits G).Nonempty := by
  intro edit
  have he : (1:ℝ) ≤ (J ∩ A.edits G).card := by exact_mod_cast card_pos.mpr edit
  obtain ⟨hj,_,hr⟩ := P.shortfall_rebate A G hx positive
  have h : P.localGap A G J ≤ (M.claims.card:ℝ)*0.019071 := by
    linarith only [P.amount_le A G M hx hq hs hsat hm,
      mul_nonneg qe_nonneg (q.hard_nn hx J),
      mul_nonneg MissBatch.rate_constants.2.2.2 (M.free_nn hx)]
  have h₁ : 0 ≤ ζ-1/3 := by norm_num [ζ,Column.zeta,Column.mu,Column.rho]
  have gap : 0.068 < (Column.v:ℝ)*((M.claims.card:ℝ)*0.019071)+(ζ-1/3)*P.lightScore A G J := by
    linarith only [hr,P.rebateAt_nn hx J,P.edits_cost A G hx hj,he,
      mul_le_mul_of_nonneg_left h v_pos.le]
  rcases low with ⟨low,small⟩|⟨low,small⟩
  · have lim : (M.claims.card:ℝ) ≤ 7 := by exact_mod_cast small
    refine gap.not_ge ((add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right lim (by norm_num)) v_pos.le)
      (mul_le_mul_of_nonneg_left low h₁)).trans ?_)
    norm_num [Column.v,ζ,Column.zeta,Column.mu,Column.rho]
  have lim : (M.claims.card:ℝ) ≤ 12 := by exact_mod_cast small
  refine gap.not_ge ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right lim (by norm_num)) v_pos.le)
    (mul_le_mul_of_nonneg_left low h₁)).trans ?_)
  norm_num [Column.v,ζ,Column.zeta,Column.mu,Column.rho]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.peak_charge
#print axioms Reservations.Bands.Region.Schedule.PriceRun.counts_no_edits
