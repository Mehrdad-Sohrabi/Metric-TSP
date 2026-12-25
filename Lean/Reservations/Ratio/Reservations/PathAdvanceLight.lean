import Reservations.PathAdvanceQuotes
import Reservations.PathAdvanceDuo

/-!
# Paying the pendant charges by an actual change of kit

For small residual test scores a single change at the most expensive
unpaid leaf covers the whole block. Odd earlier incidence permits the
stronger estimate because both branches can then be bypassed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
open Paths.Polygon.Problem (ρ ζ)
open Paths.Price (z₀)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U V Y X Z : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem light_values :
    0 ≤ ζ ∧ 12*ρ ≤ 1 ∧
    ρ + ζ*0.047 ≤ (z₀:ℝ) - Column.f ∧
    2*0.108 + ζ + 7*((Column.v:ℝ)*0.019071) ≤ 1-(Column.theta:ℝ) ∧
    2*0.108 + ζ*0.047 + 12*((Column.v:ℝ)*0.019071) ≤ 1-(Column.theta:ℝ) ∧
    0 ≤ 1-(Column.theta:ℝ) ∧ 0 < Paths.Global.T ∧
    (Column.v:ℝ)*Paths.Global.T = ρ := by
  norm_num [Paths.Global.T,Paths.Price.T,Column.theta,Column.zeta,Column.v,Column.f,
    Column.mu,Column.rho,ζ,ρ,z₀]

theorem test_covered (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ M.claims) (pos : 0 < P.netAt M W)
    (hz : Z ∈ q.ordinary) (he : (q.indexed (q.portion P.tree J)).Adj (M.claimant W) Z)
    (low : P.lightScore A G J ≤ 0.047) (few : M.claims.card ≤ 12) :
    ρ + 3*P.alternativeSum J W + ζ*P.lightScore A G J + (M.claims.card:ℝ)*P.netAt M W ≤
      q.testCredit (M.claimant W) Z ∧ 0 ≤ q.testCredit (M.claimant W) Z := by
  obtain ⟨hζ,hρ,hf,_,_,_,ht,heq⟩ := light_values
  have h := P.netAt_le M hx W
  have credit := (M.due_price hx hq hw).1
  have base := pos_of_mul_pos_right ((pos_of_mul_pos_right (pos.trans_le h) v_pos.le).trans_le credit)
    ht.le
  have fee := M.double_branch hx hq (M.claimant_pressed hx hw).host hz he
  have units : (M.claims.card:ℝ) ≤ 12 := by exact_mod_cast few
  have lim := mul_le_mul_of_nonneg_left credit v_pos.le
  rw [← mul_assoc,heq] at lim
  have cut := mul_le_mul_of_nonneg_right hρ base.le
  have count := mul_le_mul_of_nonneg_right units pos.le
  rw [netAt] at h count ⊢
  refine ⟨?_,?_⟩
  · linarith only [cut,lim,count,h,fee,hf,mul_le_mul_of_nonneg_left low hζ]
  have floor : 0 ≤ (z₀:ℝ)-Column.f := by norm_num [z₀,Column.f]
  linarith only [fee,base,floor]

theorem both_covered (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ M.claims) (pos : 0 < P.netAt M W)
    (low : (P.lightScore A G J ≤ 1 ∧ M.claims.card ≤ 7) ∨
      (P.lightScore A G J ≤ 0.047 ∧ M.claims.card ≤ 12)) :
    2*0.108 + ζ*P.lightScore A G J + (M.claims.card:ℝ)*P.netAt M W ≤
      1-(Column.theta:ℝ) := by
  obtain ⟨hζ,_,_,h₁,h₂,_⟩ := light_values
  have h := (P.netAt_le M hx W).trans (mul_le_mul_of_nonneg_left
    (M.due_price hx hq hw).2.1 v_pos.le)
  rcases low with ⟨r,k⟩|⟨r,k⟩
  · have n : (M.claims.card:ℝ) ≤ 7 := by exact_mod_cast k
    linarith only [mul_le_mul_of_nonneg_left r hζ,mul_le_mul_of_nonneg_right n pos.le,h,h₁]
  have n : (M.claims.card:ℝ) ≤ 12 := by exact_mod_cast k
  linarith only [mul_le_mul_of_nonneg_left r hζ,mul_le_mul_of_nonneg_right n pos.le,h,h₂]

theorem shortfall_light (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hm : (q.marked J).card = 0)
    (low : P.lightScore A G J ≤ 0.047 ∧ M.claims.card ≤ 12 ∨
      P.lightScore A G J ≤ 1 ∧ M.claims.card ≤ 7 ∧
        ∀ W ∈ M.claims, Odd (crossings (M.claimant W) G)) :
    P.shortfall A G J ≤ 0 := by
  by_contra! positive
  obtain ⟨hj,_,_,notPaid⟩ := P.shortfall_support A G hx positive
  have member := (mem_filter.mp hj).1
  obtain ⟨W,hw,pos,bid⟩ := P.peak_charge A G M hx hq hs hsat hm positive
  obtain ⟨V,Y,X,Z,f,hz,b,hb,m,hmem,cost,prices⟩ := P.priced_fork M hx hq hs hw pos
  have bound : (P.lightScore A G J ≤ 1 ∧ M.claims.card ≤ 7) ∨
      (P.lightScore A G J ≤ 0.047 ∧ M.claims.card ≤ 12) :=
    low.elim Or.inr fun h => .inl ⟨h.1,h.2.1⟩
  have no := P.counts_no_edits A G M hx hq hs hsat hm positive bound
  rw [not_nonempty_iff_eq_empty.mp no,card_empty,Nat.cast_zero,mul_zero,add_zero] at bid
  have hl := (P.atTree member).valid (strand_adj f.tip).1
  have hp : 0 ≤ R.price := (d.positive _).le
  have hx' := P.current_floor member (strand_adj f.first).1
  have hz' := P.current_floor member (strand_adj f.second).1
  have sur := P.surchargeAt_nn (q.strand (M.claimant W) W)
  apply notPaid
  by_cases par : Even (crossings (M.claimant W) G)
  · have lim := low.resolve_right fun h => (Nat.not_odd_iff_even.mpr par) (h.2.2 _ hw)
    obtain ⟨pay,nn⟩ := P.test_covered A G M hx hq hw pos hz f.second lim.1 lim.2
    refine P.even_payment A G hx M.path f hz no par hb ?_
    linarith only [hx',sur,bid,cost,mul_le_mul_of_nonneg_left pay hp,
      mul_le_mul_of_nonneg_right hl nn]
  have pay := P.both_covered A G M hx hq hw pos bound
  have ho : q.loss (M.claimant W) ≤ (Column.theta:ℝ) :=
    (mem_filter.mp (mem_inter.mp f.center).2).2.1
  have nn := light_values.2.2.2.2.2.1
  refine P.odd_payment A G hx member f no (Nat.not_even_iff_odd.mp par) hb hmem ?_
  change _ ≤ _ + _ + (c _ + _)
  linarith only [hx',hz',bid,prices,sur,mul_le_mul_of_nonneg_left pay hp,
    mul_le_mul_of_nonneg_right hl nn,mul_le_mul_of_nonneg_left ho (hp.trans hl)]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.shortfall_light
