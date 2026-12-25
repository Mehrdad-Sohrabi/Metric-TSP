import Reservations.PathAdvanceMoney
import Reservations.PathAdvanceRebates
import Reservations.PathAdvancePeak

/-!
# Both alternative quotations are strictly below the stop

Any higher quotation would already have paid for the whole residual
charge of its leaf from the tracking rebate. The cheaper one also has
an explicit price bound in terms of that same rebate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
open Paths.Polygon.Problem (ρ)
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U V Y : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem quote_constants :
    0.108 < paperStop ∧ ρ < 0.108 ∧
    (Column.v:ℝ)*0.019071 < 0.099*(1.57*(0.108-ρ)) := by
  norm_num [ρ,paperStop,Bprime,Column.v,Column.chi,Column.B,Column.f,Column.zeta,
    Column.mu,Column.rho]

theorem second_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hw : W ∈ M.claims) (pos : 0 < P.netAt M W)
    (hv : q.SecondChord J (M.claimant W) W V) (mass : 0.099 < q.bond q.F V W) :
    P.linkRate V W < 0.108 ∧
      ∃ b ∈ betweenEdges V W, P.replacementPrice b = R.price*(1+P.linkRate V W) := by
  have p := (M.claimant_pressed hx hw).pending hx (mem_filter.mp hw).2
  obtain ⟨hm,price,attained⟩ := P.second_quotation hx hs M.path p hv
  have h : P.edgeRebate (q.strand V W) ≤ P.alternativeSum J W :=
    single_le_sum (f:=P.edgeRebate) (fun _ he =>
      P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp (mem_filter.mp he).1).1).1) hm
  have limit : P.linkRate V W < 0.108 := by
    by_contra! big
    have lower := mul_le_mul mass.le (mul_le_mul_of_nonneg_left
      (sub_le_sub big le_rfl) (by norm_num : (0:ℝ) ≤ 1.57))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr quote_constants.2.1.le))
      (q.bond_nn hx q.F V W)
    have upper := mul_le_mul_of_nonneg_left (M.due_price hx hq hw).2.1 v_pos.le
    rw [netAt] at pos
    linarith only [quote_constants.2.2,lower,upper,pos,h,price]
  exact ⟨limit,attained (limit.trans quote_constants.1)⟩

theorem low_link (hx : x ∈ subtourLP n) (hs : S.Ordinary)
    (hw : W ∈ M.claims) (hv : q.SecondChord J (M.claimant W) W V)
    (hy : q.SecondChord J (M.claimant W) W Y) (ne : V ≠ Y)
    (mass : 0.2659 < q.bond q.F V W + q.bond q.F Y W)
    (low : P.linkRate V W ≤ P.linkRate Y W) :
    P.linkRate V W ≤ ρ + 3*P.alternativeSum J W := by
  have p := (M.claimant_pressed hx hw).pending hx (mem_filter.mp hw).2
  by_cases small : P.linkRate V W ≤ ρ
  · have hn : 0 ≤ P.alternativeSum J W := sum_nonneg fun _ he =>
      P.edgeRebate_nn hx (mem_sdiff.mp (mem_inter.mp (mem_filter.mp he).1).1).1
    linarith only [small,hn]
  have h₁ := (P.second_quotation hx hs M.path p hv).2.1
  have h₂ := (P.second_quotation hx hs M.path p hy).2.1
  have h₃ := P.pair_rebate hx hs M.path p ne hv hy
  have h₄ := mul_le_mul_of_nonneg_left low (q.bond_nn hx q.F Y W)
  have h₅ := mul_le_mul_of_nonneg_right mass.le (sub_nonneg.mpr (le_of_not_ge small))
  linarith only [h₁,h₂,h₃,h₄,h₅,small]

theorem priced_fork (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hw : W ∈ M.claims) (pos : 0 < P.netAt M W) :
    ∃ V Y X Z, q.Fork (q.portion P.tree J) J (M.claimant W) W V Y X Z ∧ Z ∈ q.ordinary ∧
      ∃ b ∈ betweenEdges V W, ∃ m ∈ betweenEdges Y W,
        P.replacementPrice b ≤ R.price*(1+ρ+3*P.alternativeSum J W) ∧
        P.replacementPrice b + P.replacementPrice m ≤ R.price*(2+2*0.108) := by
  have p := (M.claimant_pressed hx hw).pending hx (mem_filter.mp hw).2
  have h : 0 < M.leftAt W := pos_of_mul_pos_right (pos.trans_le (P.netAt_le M hx W)) v_pos.le
  have ex : ∃ V Y, V ≠ Y ∧ q.SecondChord J (M.claimant W) W V ∧
      q.SecondChord J (M.claimant W) W Y ∧ 0.099 < q.bond q.F V W ∧
      0.099 < q.bond q.F Y W ∧ 0.2659 < q.bond q.F V W + q.bond q.F Y W ∧
      P.linkRate V W ≤ P.linkRate Y W := by
    obtain ⟨V,Y,ne,hv,hy,mv,my,mass⟩ := M.strong_senders hx hq hw h
    rcases le_total (P.linkRate V W) (P.linkRate Y W) with low|low
    · exact ⟨V,Y,ne,hv,hy,mv,my,mass,low⟩
    exact ⟨Y,V,ne.symm,hy,hv,my,mv,by rwa [add_comm],low⟩
  obtain ⟨V,Y,ne,hv,hy,mv,my,mass,low⟩ := ex
  obtain ⟨X,Z,f,_,hz⟩ := p.fork M.path ne hv hy
  obtain ⟨lv,b,hb,eb⟩ := P.second_limit M hx hq hs hw pos hv mv
  obtain ⟨ly,m,hm,em⟩ := P.second_limit M hx hq hs hw pos hy my
  refine ⟨V,Y,X,Z,f,hz,b,hb,m,hm,?_,?_⟩
  · rw [eb,add_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (P.low_link M hx hs hw hv hy ne mass low)) (d.positive R.level).le
  rw [eb,em,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [lv,ly]) (d.positive R.level).le

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.priced_fork
