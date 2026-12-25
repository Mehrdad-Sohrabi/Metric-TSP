import Reservations.PathAdvanceHalf
import Reservations.PathAdvanceLight

/-!
# Paying up to four exceptional leaves regardless of earlier parity

A two-color support gives half of the aggregate test weight. If that
income is too small, so is the amount a new reservation must earn.
The same argument works when the outward chord penalty is at most
five percent of the reduced weight. Edited blocks are included.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
open Paths.Polygon.Problem (ρ ζ)
open Paths.Price (z₀)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U V Y X Z : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem four_values :
    (ζ-0.475)*12.5 + 4*ζ ≤ 0 ∧ 4*((Column.v:ℝ)*0.019071) < 0.04 ∧
    2*0.108 + 16.5*((Column.v:ℝ)*0.019071) ≤ 1-(Column.theta:ℝ) ∧
    13.75*ρ ≤ 1 ∧ ρ + 2.75*((Column.v:ℝ)*0.019071) ≤ (z₀:ℝ)-Column.f := by
  norm_num [ζ,ρ,z₀,Column.theta,Column.zeta,Column.v,Column.f,Column.mu,Column.rho]

theorem four_test (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ M.claims) (pos : 0 < P.netAt M W)
    (hz : Z ∈ q.ordinary) (he : (q.indexed (q.portion P.tree J)).Adj (M.claimant W) Z) :
    ρ + 3*P.alternativeSum J W + 16.5*P.netAt M W ≤ q.testCredit (M.claimant W) Z ∧
    0 ≤ q.testCredit (M.claimant W) Z := by
  obtain ⟨_,_,_,_,_,_,ht,heq⟩ := light_values
  have h := P.netAt_le M hx W
  obtain ⟨credit,cap,_⟩ := M.due_price hx hq hw
  have base := pos_of_mul_pos_right ((pos_of_mul_pos_right (pos.trans_le h) v_pos.le).trans_le credit)
    ht.le
  have fee := M.double_branch hx hq (M.claimant_pressed hx hw).host hz he
  have lim := mul_le_mul_of_nonneg_left credit v_pos.le
  rw [← mul_assoc,heq] at lim
  obtain ⟨_,_,_,hρ,hf⟩ := four_values
  have cut := mul_le_mul_of_nonneg_right hρ base.le
  rw [netAt] at h ⊢
  refine ⟨?_,?_⟩
  · linarith only [cut,lim,h,fee,hf,mul_le_mul_of_nonneg_left cap v_pos.le]
  have floor : 0 ≤ (z₀:ℝ)-Column.f := by norm_num [z₀,Column.f]
  linarith only [fee,base,floor]

theorem shortfall_four (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (ha : A.AllShares) (hm : (q.marked J).card = 0)
    (cheap : P.simpleEligible A G J) (few : M.claims.card ≤ 4) :
    P.shortfall A G J ≤ 0 := by
  by_contra! positive
  obtain ⟨hj,_,_,notPaid⟩ := P.shortfall_support A G hx positive
  have member := (mem_filter.mp hj).1
  obtain ⟨W,hw,pos,bid⟩ := P.peak_charge A G M hx hq hs hsat hm positive
  have hp : 0 < R.price := d.positive _
  have req : R.price*P.bestOffer A G J < R.price*P.bestOffer A G J + P.request A G J := by
    have pos' : 0 < P.requested A G J := positive.trans_le (sub_le_self _ (P.extraBid_nn A G J _))
    exact lt_add_of_pos_right _ (pos'.trans_le (le_max_right _ _))
  have h := lt_of_mul_lt_mul_left (req.trans_le bid) hp.le
  have hc : (M.claims.card:ℝ) ≤ 4 := by exact_mod_cast few
  have fee := mul_le_mul_of_nonneg_right hc pos.le
  have net := (P.netAt_le M hx W).trans
    (mul_le_mul_of_nonneg_left (M.due_price hx hq hw).2.1 v_pos.le)
  obtain ⟨hζ,he,hodd,_⟩ := four_values
  have no : ¬(J ∩ A.edits G).Nonempty := by
    intro edit
    linarith only [h,fee,net,he,P.edit_half A G hx hq ha hj edit cheap]
  rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero,mul_zero,add_zero] at bid h
  have cost' : ζ*P.lightScore A G J ≤ 12.5*P.netAt M W := by
    have low := P.no_edit_half A G hx hj no cheap
    by_cases nn : 0 ≤ P.lightScore A G J
    · have scale : ζ ≤ 3.125*(0.475-ζ) := by linarith only [hζ]
      linarith only [h,fee,low,mul_le_mul_of_nonneg_right scale nn]
    exact (mul_nonpos_of_nonneg_of_nonpos light_values.1 (le_of_not_ge nn)).trans
      (mul_nonneg (by norm_num) pos.le)
  have cap : R.price*P.bestOffer A G J + P.request A G J ≤ R.price*(16.5*P.netAt M W) :=
    bid.trans (mul_le_mul_of_nonneg_left (by linarith only [fee,cost']) hp.le)
  obtain ⟨V,Y,X,Z,f,hz,b,hb,m,hmem,cost,prices⟩ := P.priced_fork M hx hq hs hw pos
  have hl := (P.atTree member).valid (strand_adj f.tip).1
  have hx' := P.current_floor member (strand_adj f.first).1
  have hz' := P.current_floor member (strand_adj f.second).1
  have sur := P.surchargeAt_nn (q.strand (M.claimant W) W)
  apply notPaid
  by_cases par : Even (crossings (M.claimant W) G)
  · obtain ⟨pay,nn⟩ := P.four_test M hx hq hw pos hz f.second
    refine P.even_payment A G hx M.path f hz no par hb ?_
    linarith only [hx',sur,cap,cost,mul_le_mul_of_nonneg_left pay hp.le,
      mul_le_mul_of_nonneg_right hl nn]
  have pay : 2*0.108 + 16.5*P.netAt M W ≤ 1-(Column.theta:ℝ) := by linarith only [net,hodd]
  have ho : q.loss (M.claimant W) ≤ (Column.theta:ℝ) :=
    (mem_filter.mp (mem_inter.mp f.center).2).2.1
  have nn := light_values.2.2.2.2.2.1
  refine P.odd_payment A G hx member f no (Nat.not_even_iff_odd.mp par) hb hmem ?_
  change _ ≤ _ + _ + (c _ + _)
  linarith only [hx',hz',cap,prices,sur,mul_le_mul_of_nonneg_left pay hp.le,
    mul_le_mul_of_nonneg_right hl nn,mul_le_mul_of_nonneg_left ho (hp.le.trans hl)]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shortfall_four
